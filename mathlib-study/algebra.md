# mathlib study: the algebraic hierarchy

Where mathlib's algebra corner carries ad-hoc structure, asymmetry, and undetermined
choices — and where those come from.

Source read: `langlands/.lake/packages/mathlib` @ `520045ab14`, toolchain `lean4:v4.32.1`.
All paths below are relative to that checkout. Anything not read directly from source is
marked **[speculation]**.

---

## 0. The one root cause

Almost every finding below reduces to one fact about Lean's kernel, and mathlib states it
itself in `library_note «forgetful inheritance»` (`Mathlib/Algebra/Group/Defs.lean:441-489`):

> However, this creates diamond problems, and a better approach is to let `rich` extend
> `poor` and have a field saying that `F R = P`.

> These would be the same topology, but not definitionally, which means that from the point
> of view of Lean's kernel, there would be two different `TopologicalSpace` instances on the
> product. [...] This approach has created an instance diamond that does not commute
> definitionally.

> Note also that, when `P` is a proposition, there is no such issue as any two proofs of `P`
> are definitionally equivalent in Lean.

That last sentence is the whole rule: **Prop fields are free; data fields are not.** Every
redundant field in the hierarchy is mathematically-determined data that got frozen into a
structure because propositional uniqueness is not definitional uniqueness.

Everything in §1-§4 is a consequence. §5-§7 are the second-order costs (naming, migration
debt, tactic infrastructure).

---

## 1. Data that is provably derived, stored anyway

### 1.1 mathlib proves its own fields redundant

`Mathlib/Algebra/Group/Ext.lean` is the sharpest single file in the study.

- `Monoid.ext` (:38-51) takes **only** `h_mul` and *proves* `m₁.npow = m₂.npow`.
- `DivInvMonoid.ext` (:121-137) takes `h_mul` + `h_inv`, derives `div` and `zpow`.
- `Group.ext` (:144-154) takes **only** `h_mul`, derives `one`, `inv`, `div`, `zpow`, `npow`.

The file header (:17-20) states the method: build a monoid hom between the two structures on
the same carrier, then apply `MonoidHom.map_div` / `map_pow`.

So mathlib contains a proof, for each of these fields, that it carries no information. They
exist purely to be definitionally controllable. Same shape outside algebra:
`MetricSpace.ext` (`Mathlib/Topology/MetricSpace/Defs.lean:73-77`) needs only `toDist`, with
uniformity/topology/bornology all forced.

### 1.2 The inventory of stored-but-derived data

| Field | Where | Note |
|---|---|---|
| `Monoid.npow` + `npow_zero`/`npow_succ` | `Algebra/Group/Defs.lean:673` | see §1.3 — exists for `to_additive`, not math |
| `AddMonoid.nsmul` | `:662` | genuine diamond reason (`Polynomial ℕ`) |
| `DivInvMonoid.div` + `div_eq_mul_inv` | `:978-1007` | `div` is data despite being `a * b⁻¹` |
| `DivInvMonoid.zpow` + 3 laws | `:978-1007` | |
| `AddMonoidWithOne.natCast` + 2 laws | `Data/Nat/Cast/Defs.lean:64` | header: *"there exists a **unique** such homomorphism and we store it"* |
| `AddGroupWithOne.intCast` + 2 laws | `Data/Int/Cast/Defs.lean:40` | |
| `DivisionSemiring.nnratCast`, `nnqsmul` | `Algebra/Field/Defs.lean:88` | |
| `DivisionRing.ratCast`, `qsmul` | `Algebra/Field/Defs.lean:116` | |
| `Algebra.toSMul` + `smul_def'` | `Algebra/Algebra/Defs.lean:~95` | carries both `•` and the ring hom, plus the compatibility proof |

`DivisionRing`'s docstring is the most explicit admission in the hierarchy
(`Algebra/Field/Defs.lean:106-112`):

> Those two fields are needed to implement the `DivisionRing K → Algebra ℚ K` instance since
> we need to control the specific definitions for some special cases of `K` (in particular
> `K = ℚ` itself). See also note [forgetful inheritance].

and the `qsmul` doc (:144-149) hands the user the escape valve directly: *"Unless there is a
risk of a `Module ℚ _` instance diamond, write `qsmul := _`."* — i.e. whether you must supply
this field depends on facts about your specific type, not about fields.

So: **mathlib's definition of a field is polluted with rational-number casts.** If the goal
is a crystal, that's probably the single sharpest place to aim.

### 1.3 A field that exists to feed a tactic

`Monoid.npow` has no mathematical or diamond motivation. The design note at
`Algebra/Group/Defs.lean:512` says so:

> The tactic `to_additive` transfers definitions and results from multiplicative monoids to
> additive monoids. To work, **it has to map fields to fields**. This means that we should
> also add corresponding fields to the multiplicative structure `Monoid` [...] **These
> problems do not come up in practice.**

`nsmul` has a real reason (defeq diamond for `SMul ℕ (Polynomial ℕ)`, `:496-510`). `npow` is
the mul side paying the add side's bill so a metaprogram's field-to-field map lands.

The argument *order* was bent for the same reason (`Tactic/Translate/ToAdditive.lean:190-194`):
`NPow.npow n x` has its arguments "unnaturally" ordered relative to `x ^ n` so it matches
`NSMul.nsmul n x`. The payoff is one line — `Algebra/Group/TypeTags/Basic.lean:264`,
`nsmul := h.npow`, a bare field copy with no flip.

Further down the same road: `Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean:40` and
`BigOperators/Finprod.lean:72` both say the codomain must be the first argument of every big
operator "**necessary for the heuristic in `@[to_additive]`**". Hundreds of declarations have
their signature dictated by a tactic's guess.

### 1.4 Definitions that exist to control the unfolder

- `DivInvMonoid.div'` (`Algebra/Group/Defs.lean:948-955`) is a separate top-level def rather
  than an inline default, explicitly *"so that the `Div` field [...] will not be unfolded at
  `.instance` transparency."*
- `AddMonoidWithOne.unary` (`Data/Nat/Cast/Defs.lean:150`) vs `.binary` (`:154`) — two
  implementations of the *same structure* differing only in the `natCast` data field (unary
  recursion vs `Nat.binCast`), offered as a performance choice. That is only a choice
  because the cast is data.
- `Real`'s `zero`/`one`/`add`/`neg`/`mul`/`inv'`/`lt`/`le`/`sup`/`inf` are each a
  `private irreducible_def` (`Data/Real/Basic.lean`), deliberately irreducible so defeq
  machinery can't unfold into raw Cauchy terms — each then needing a paired
  `ofCauchy_add`-style unwrapping lemma.

### 1.5 `Module ℕ` / `Module ℤ`: the duplication is admitted and repaired

`AddCommMonoid M` and `Module ℕ M` are the same information. mathlib keeps both:
`AddCommMonoid.toNatModule` and `AddCommGroup.toIntModule`
(`Mathlib/Algebra/Module/NatInt.lean:60, 75`), and then has to *prove the diamond away* with
`AddCommMonoid.subsingletonNatModule` (:141) and `subsingletonIntModule` (:195). The `nsmul`
field from §1.2 exists precisely so those instances agree definitionally.

---

## 2. The undetermined choices (fiat)

These are places where a genuinely undetermined value was pinned by decree. Note these are a
*different* failure from §1: the fields are Prop, not data. The ad-hocness is upstream — in
the decision to make a partial operation total. **[speculation: that framing is my reading;
mathlib doesn't draw this line explicitly.]**

- **`0⁻¹ = 0` is an axiom of the class, not a downstream lemma.**
  `Mathlib/Algebra/GroupWithZero/Defs.lean:227-231`:
  ```
  class GroupWithZero (G₀ : Type u) extends MonoidWithZero G₀, DivInvMonoid G₀, Nontrivial G₀ where
    protected inv_zero : (0 : G₀)⁻¹ = 0
    protected mul_inv_cancel (a : G₀) : a ≠ 0 → a * a⁻¹ = 1
  ```
  You cannot instantiate `GroupWithZero` without endorsing the junk value. `DivisionRing`
  repeats it at `Algebra/Field/Defs.lean:121` — *"The inverse of `0` is `0` by convention."*
  Also note `Nontrivial` is baked in, so the zero ring is excluded by fiat too.

- **The fiat leaks upward into the coercion.** `Algebra/Field/Defs.lean` Field docstring:
  *"If the field has positive characteristic `p`, our division by zero convention forces
  `ratCast (1 / p) = 1 / 0 = 0`."* — ℚ → K is not a ring hom in char p, *because of* a
  totality choice two levels down.

- **`Nat` subtraction truncates** (`Init/Prelude.lean:2107-2120`, `Nat.pred 0 = 0` at
  `:1959`). mathlib's answer is a whole class: `OrderedSub`
  (`Algebra/Order/Sub/Defs.lean:56`), one field `tsub_le_iff_right`. Cost: ~765-1105 lines,
  72 distinct `tsub_*` names, plus `AddLECancellable` (49 distinct lemmas) which exists
  because truncated subtraction isn't cancellative, so cancellability becomes a per-element
  hypothesis instead of a global fact.
  *Fairness*: `OrderedSub` is not purely a ℕ workaround — real instances for `Multiset`,
  `WithTop`, `ENNReal`, `Finsupp`, `DFinsupp`, `Language`, `NNRat`, and
  `AddGroup.toOrderedSub`. It's a genuine abstraction ℕ motivates. But ℕ's own instance
  (`Algebra/Order/Group/Nat.lean:38-42`) is a bespoke hand induction.

- **`x / 0 = 0`, `x % 0 = x`** uniformly (`Init/Data/Int/DivMod/Basic.lean:24-25`); for ℕ
  it's in the definition itself (`Init/Prelude.lean:2166`, `Nat.div` is a `dite` on `0 < y`).
  The junk value was chosen so `x % y + (x / y) * y = x` stays unconditional.

- **Integer division has four conventions**, all in Lean core
  (`Init/Data/Int/DivMod/Basic.lean`): `ediv`/`emod` (:74/:106), `tdiv`/`tmod` (:178/:211),
  `fdiv`/`fmod` (:241/:271), `bdiv`/`bmod` (:339/:315, balanced, used by `omega`). `/` and `%`
  are `ediv`/`emod` (:111, :117), reason given as *"for compatibility with SMT-LIB and
  Mathlib"*. The file's own "Historical notes" (:27-41) records that `/` was `tdiv` until Sept
  2024, was renamed, and the old `div`/`mod` were **deleted outright** in Dec 2024 rather
  than aliased — confirmed, zero hits for `Int.div`/`Int.mod` in core, batteries or mathlib.
  So `/` on ℤ silently changed rounding convention during the repo's life.
  Cost: ~500 mirrored lemmas (core has ~163 `ediv`, 121 `emod`, 80 `tdiv`, 74 `fdiv`, 69
  `fmod`, 50 `tmod`; batteries zero; mathlib 36).

- Other junk-total ops: `Nat.sqrt` (floor), `Nat.log` (`Data/Nat/Log.lean`, floor, and `0`
  for base ≤ 1).

- **`DivisionMonoid`'s axioms are admitted arbitrary.** `Algebra/Group/Defs.lean:916-946`
  calls `DivInvMonoid`/`SubNegMonoid` and `DivisionMonoid`/`SubtractionMonoid` *"those two
  pairs of made-up classes"* and says *"The axioms are pretty arbitrary (many other
  combinations are equivalent to it), but they are independent"* — then gives four
  independence counterexamples and notes `ENNReal` doesn't fit.

**Not a clash today**: `EuclideanDomain ℤ` (`Algebra/EuclideanDomain/Int.lean:21-27`) agrees
with `HDiv` exactly. **[speculation]** a mismatch plausibly existed pre-Sept-2024 when `/`
was `tdiv`, but `git log --follow` only reaches a 2023 split commit that already used `ediv`.
Do not build on that.

---

## 3. The multiplicative/additive split

### 3.1 `to_additive` is not a proof that the two theories are the same

`Mathlib/Tactic/Translate/Core.lean` (1310 lines) + `Translate/ToAdditive.lean` (431) +
`Translate/GuessName.lean` (203). Two layers:

- **Names**: `guessName` splits an identifier on camelCase/underscores and maps word-by-word
  through `nameDict` (`ToAdditive.lean:288`, 44 entries: `one→Zero`, `mul→Add`, `inv→Neg`,
  `prod→Sum`, …), then a **second** pass `abbreviationDict` (:337, 48 entries) patches the
  places the first gives nonsense: `zeroLE→Nonneg`, `ltzero→Neg`, `negFun→InvFun`. The second
  dictionary exists because the first is wrong. The translation operates on *English*.
- **Terms**: `applyReplacementFun` (`Core.lean:450`) swaps registered constants unless
  `shouldTranslate` (:381) spots a "fixed type" in the relevant argument — the heuristic is
  literally "look at argument N, if it contains a bare unapplied constant like `ℕ`/`ℝ`, don't".
  Plus a special case at :486 rewriting the numeral `1` to `0` inside `OfNat`.

No soundness argument anywhere; every output is just re-typechecked, and where it fails a
human writes the additive version by hand.

### 3.2 The biggest finding: structures are never generated

`Translate/ToAdditive.lean:33` — transports "theorems and definitions (**but not inductive
types and structures**)", and :221 — *"If `src` is a structure, then the additive version has
to be already written manually."*

**So every class in the algebraic hierarchy is typed out twice by hand.** Verified:
`ZeroHom`/`OneHom`, `AddHom`/`MulHom`, `AddMonoidHom`/`MonoidHom` and all their `…Class`
mirrors (`Algebra/Group/Hom/Defs.lean:85,95,114,126,144,158` then `177,187,294,308,366,378`);
`IsOrderedAddMonoid`/`IsOrderedMonoid` (`Algebra/Order/Monoid/Defs.lean:27,33`);
`AddAction`/`MulAction` (`Algebra/Group/Action/Defs.lean:119,135` — they don't even use the
same variable letters). And `Algebra/Group/TypeTags/Basic.lean` — the file that *defines* the
duality via `Additive`/`Multiplicative` — has **60 instances and zero `to_additive`**.

Scale: 16273 occurrences of `to_additive` across 668 of 8264 files. Large, but all in the
lemma layer. The **definitional** layer is 100% manual duplication.

### 3.3 It isn't an involution, and the code says so

`to_dual` is a second client of the same framework (`Tactic/Translate/ToDual.lean`). Compare:
`ToAdditive.lean:403` sets `isDual := false`; ToDual sets it true, and `Core.lean:296` acts on
it — *if dual, also insert the reverse translation*. Order duality is a real ℤ/2 action so the
framework can auto-derive both directions. Mul/add cannot, and the flag is the admission.

Worse, it's a **chain**: `nameDict` has `pow → NSMul`, so `Pow`'s image is `SMul`, whose own
image is `VAdd`. 62 sites apply the attribute twice to get three lemmas out of one
(`Algebra/Notation/Prod.lean:136-151`, `Algebra/Order/Group/Synonym.lean:42-354`, …). That's a
partial order, not a symmetry. The `(reorder := …)` hatch (~40 sites) exists essentially
entirely for this corner, because `a ^ n` and `n • a` put the count on opposite sides.

### 3.4 Where the duality flatly doesn't exist

- **`GroupWithZero`**: zero `to_additive` in the entire `Algebra/GroupWithZero/` tree (33
  files). Structurally impossible — the multiplicative absorbing element *is* the additive
  identity, so the "dual" would be a monoid whose identity absorbs, i.e. trivial.
- **Ordered-with-zero**: `Algebra/Order/GroupWithZero/` has 1 in the whole tree.
  `PosMulMono`/`MulPosMono`/`PosMulStrictMono` (`GroupWithZero/Defs.lean:94-156`) are
  unmirrorable: "multiplication by a nonnegative preserves order" has no additive reading.
- **Truncated subtraction**: `Algebra/Order/Sub/` is 0 throughout.
  `Algebra/Order/Interval/Basic.lean:307` says why: *"Subtraction is defined more generally
  than division so that it applies to `ℕ` (and `OrderedDiv` is not a thing and probably should
  not become one). However, this means that we can't use `to_additive` in this section."*
  Confirmed: `OrderedDiv` does not exist.
- **Rings**: `Algebra/Order/Ring/` has exactly one `to_additive` (`Ring/Abs.lean:27`), and
  even that one is a failure case — it states `|a ^ n|ₘ = |a|ₘ ^ |n|` where the outer bars are
  multiplicative but `|n|` is ordinary `abs` on ℤ. The moment `+` and `*` share a type, the
  framing collapses.
- **`Equiv.Perm`**, **`ZMod`**: tagged `to_additive_dont_translate`
  (`Algebra/Group/End.lean:66`, `Data/ZMod/Defs.lean:141`).
- **`Monoid.End`** (`Algebra/Group/Hom/Defs.lean:956`) carries `@[to_additive,
  to_additive_dont_translate]` *simultaneously* — generate the twin, but forbid anything
  downstream from treating its composition as dualizable. The twin exists and is not a twin.
- **`WithTop`**: mirrored for `One`/`Zero` and order, then ~45 additive-only hand-written
  decls from `Algebra/Order/Monoid/Unbundled/WithTop.lean:101`. Multiplication on `WithTop`
  lives in a different file, needs `[DecidableEq α]`, and picks `⊤ * 0 = 0` by fiat. The
  mul-side "adjoin an element" isn't `WithBot`, it's `WithZero`, and
  `Algebra/Order/Monoid/ToMulBot.lean` exists solely to state the coherence
  `WithZero (Multiplicative α) ≃* Multiplicative (WithBot α)` — 8 decls, 0 `to_additive`.
  That file *is* the seam.
- **`Algebra/FiveLemma.lean:78`** writes `attribute [-instance] PUnit.commRing in` before a
  `@[to_additive]` lemma — they locally delete a ring instance to keep the fiction intact.

Missing-for-no-reason (just nobody did it): `Order/Monoid/NatCast.lean` (17 decls, 0 attrs),
`Order/Monoid/Canonical/Basic.lean` (13/0), `Order/Group/MinMax.lean`, and
`Order/Group/Finset.lean` where the mul docstrings literally point at the additive-only
versions. Multiplicative-only: `Order/Group/End.lean` (24/0),
`Order/Monoid/Unbundled/Units.lean` (24/0 — `AddUnits` exists, nobody built the order API).

### 3.5 Invented preimages — machinery *generating* ad-hoc structure

The concept everyone wants is the additive one; the multiplicative one was invented so the
additive one could be derived:

- `mabs` (`Algebra/Order/Group/Unbundled/Abs.lean:39`, `a ⊔ a⁻¹`, notation `|a|ₘ`) exists so
  `abs` can be its `to_additive` image.
- `oneLePart`/`leOnePart` (`Order/Group/PosPart.lean`) → `posPart`/`negPart`.
- `IsSquare` (`Algebra/Group/Even.lean:57`) → `Even`.

And mathlib knows: `CanonicallyOrderedMul`'s docstring (`Order/Monoid/Canonical/Defs.lean:44`)
says **"Examples seem rare."** Its additive twin says "satisfied by the natural numbers". One
half is load-bearing, the other is decoration.

The naming bleeds even where the math mirrors cleanly: `one_le_oneLePart → posPart_nonneg`,
`sup_sq_eq_mul_mul_mabs_div → two_nsmul_sup_eq_add_add_abs_sub`, with a live TODO at
`PosPart.lean:81` (`-- to_additive guesses nonposPart`). The vocabulary
nonneg/pos/nonpos/neg has no multiplicative counterpart, so `abbreviationDict` hardcodes it —
and it leaks back: `Algebra/Order/Group/Abs.lean:219` is named `mabs_div_pos`, a
multiplicative lemma saying "pos" because `1 < x` had no word.

### 3.6 Escape hatches, counted

| hatch | uses in `Mathlib/` |
|---|---|
| `to_additive_ignore_args` | 2 |
| `to_additive_dont_translate` | 4 |
| `to_additive_do_translate` | 3 |
| explicit `(relevant_arg := …)` | 1 |
| `insert_to_additive_translation` | 4 |
| per-lemma `(dont_translate := …)` | ~215 (~all `MonoidAlgebra`) |
| `to_additive existing` | ~200 |
| double `(attr := to_additive)` | 62 (all Pow/SMul) |
| explicit name override | ~8-9% of all uses |

The low counts cut the *other* way from what you'd guess: the heuristic mostly works, so the
real evidence of breakage isn't in the hatches — it's in the files with **zero**
`to_additive` that obviously should have had it (§3.4).

The 4 `insert_to_additive_translation` entries (`FreeGroup`, `QuotientGroup`, `Localization`,
`LinearOrderedCommGroup`) need hardcoded dictionary entries because their *names* contain no
translatable substring.

Also: `Core.lean:844-854` notes `isDefEq` checks *"fail systematically for `to_additive`-
generated additive lemmas"*, so `@[defeq]` is manually re-promoted "to keep the simp/dsimp
behaviour symmetric" — the generated side is not behaviourally identical and the symmetry is
patched back on. And `Core.lean:418` documents a known-wrong special case left in place:
*"We do not translate the order on `Prop`. TODO: We also don't want to translate the category
on `Type u`. Unfortunately, replacing `.sort 0` with `.sort _` here breaks some uses of
`to_additive` on `MonCat`."*

---

## 4. The typeclass lattice

### 4.1 The stated policy is demand-driven, not completeness-driven

`Mathlib/Algebra/HierarchyDesign.lean` is thinner than its reputation — 324 lines, mostly a
*checklist* (add `Prod.Z`, `Pi.Z`, `ULift.Z`, `SubZ`…). It disclaims itself: *"This library
note is not intended as a design document justifying and explaining the history of mathlib's
algebraic hierarchy!"* Its `## TODO` (:18) reads "Add sections about algebra-order … mixins" —
the corner in question is the one the meta-doc never got written for.

What it does commit to (:35-48): new classes only when there's "real mathematics to be done
with them" **or** "a meaningful gain in simplicity"; and

> Generally in mathlib we use the extension mechanism […] rather than mixins […] in part
> because of the potential blow-up in term sizes. **However there is tension here, as it
> results in considerable duplication in the API.**

That policy predicts exactly what's there: some sublattices complete, others holey, with no
principle distinguishing them beyond who showed up.

### 4.2 Complete products

- **The ring ladder is now full**: all 16 of {NonUnital?} × {NonAssoc?} × {Semi|full} ×
  {Comm?} exist (`Algebra/Ring/Defs.lean:121,124,127,143,131,134,137,148` + the eight Comm
  mirrors at 214,222,226,230,394,398,401,415). **The module doc at :28 still says "Some
  combinations are not defined yet because they haven't found use" — that comment is stale.**
  The doc admitting gaps outlived the gaps. The hand-patched
  `attribute [instance 100] NonAssocCommRing.to…` at :404-406 is the mark of a late fill-in.
- **Covariance**: {Mul,Add} × {Left,Right} × {Mono, StrictMono, ReflectLT, ReflectLE}, all 16
  present (`Algebra/Order/Monoid/Unbundled/Defs.lean`).
- **Division/Field**: `DivisionSemiring`/`DivisionRing`/`Semifield`/`Field`
  (`Algebra/Field/Defs.lean:88,116,168,180`) is a complete 2×2, and there is *correctly* no
  `NonUnitalDivisionRing` — inverses presuppose a unit. That's the right shape of missing.

### 4.3 Holes the mathematics doesn't justify

- **No `CancelSemigroup`, no `CancelCommSemigroup`** — the both-sided rung only appears one
  level up at `CancelMonoid` (`Algebra/Group/Defs.lean:857`), though
  `LeftCancelSemigroup`(:303)/`RightCancelSemigroup`(:330) both exist.
- **`CancelCommMonoid extends CommMonoid, LeftCancelMonoid`** (:866) — left only, with the
  right side recovered via `CommMagma.IsLeftCancelMul.toIsRightCancelMul` (:276). Principled
  (comm collapses the axis) but the naming hides it, and nothing says why *left* is canonical.
  No `LeftCancelCommMonoid`/`RightCancelCommMonoid` exist.
- **No one-sided cancel-with-zero** at all; that corner jumped from Prop mixins to the
  bundled both-sided class — which is now being retired:
  `CancelMonoidWithZero`/`CancelCommMonoidWithZero` (`GroupWithZero/Defs.lean:143,195`) are
  `@[deprecated "Use [MonoidWithZero M₀] [IsCancelMulZero M₀]." (since := "2026-01-11")]` and
  demoted from `class` to `structure`.
- **No `CommSemigroupWithZero`, no `CommMulZeroClass`** despite being perfectly meaningful.
- **Distributivity is deliberately not multiplied in.** `LeftDistribClass`/`RightDistribClass`
  exist as Prop mixins (`Ring/Defs.lean:71,76`) and are used for one-sided lemmas
  (`mul_add_one`/`add_one_mul`, :164-174), but `Distrib` (:64) bundles both and there is **no
  near-ring class**. The axis exists and the explosion is capped — inconsistent with how
  Cancel *was* multiplied in.
- **No noncommutative ordered monoid**: `IsOrderedMonoid` requires `[CommMonoid α]`
  (`Order/Monoid/Defs.lean:34`).

### 4.4 `Comm` violates mathlib's own rule, and got a bolt-on

`mul_comm` is a Prop, so by §0's logic `Comm*` should be a mixin. It isn't — `CommMagma`,
`CommSemigroup`, `CommMonoid`, `CommGroup`, `CommRing` all structure-extend, and
`library_note «commutative subobjects»` (`HierarchyDesign.lean:281`) states it as fact.

Then the mixin was added anyway — `IsMulCommutative`/`IsAddCommutative`
(`Group/Defs.lean:201,206`) — because commutativity of a *subobject* is conditional. The note
is candid about the cost: the bridge instances "are only available inside the
`IsMulCommutative` scope and are simultaneously given the very low priority `50`", explicitly
"to avoid deleterious effects to type class synthesis". And **`Algebra/Ring/Defs.lean:441-531`
is ninety lines of near-identical scoped priority-50 instances**, one per rung of the ring
ladder, identical copy-pasted docstrings, doing nothing but re-deriving `Comm*` from
`IsMulCommutative`.

One axis encoded twice, with the redundancy paid in a wall of boilerplate that has to be
scope-quarantined so it doesn't wreck inference.

### 4.5 Representation is inconsistent *within* single families

- In `Order/Monoid/Unbundled/Defs.lean`: `MulLeftMono`/`MulRightMono`/`…StrictMono`/
  `…ReflectLT` are `abbrev`s over `Covariant/ContravariantClass` (:132,140,166,174,200,208),
  while `MulLeftReflectLE`/`MulRightReflectLE`/`AddLeftReflectLE`/`AddRightReflectLE` are
  standalone `class`es with hand-written fields (:234,242,248,255) — and the Add ones are
  hand-written rather than generated. **:59 is a `## TODO`: "This is unergonomic. Inline in
  `MulLeftMono` and friends."** One quarter migrated, three not. A migration caught mid-stride
  in a single file.
- The *same* split happens independently in `Order/GroupWithZero/Defs.lean`: the
  `PosMulMono`/`PosMulStrictMono`/`MulPosMono`/`MulPosStrictMono` four are standalone classes
  with explicit fields (:99ff), the four `…Reflect…` ones `extends ContravariantClass`.
- The module doc of `Order/Monoid/Unbundled/Defs.lean` is written in the **first person** —
  "these are the only two typeclasses that I have used" — an individual's design note left in
  place as the canonical documentation.

### 4.6 The order migration: real, and unevenly finished

- `Algebra/Order/Ring/Defs.lean` now contains **exactly two classes**: `IsOrderedRing`(:71)
  and `IsStrictOrderedRing`(:81). The whole `OrderedSemiring`/`OrderedRing`/
  `StrictOrderedSemiring`/`LinearOrderedRing`/`LinearOrderedCommRing` tower is *deleted*, not
  deprecated-aliased. Its file doc (:24-33) states the intended factorisation:
  "Each typeclass here comprises an algebraic class × an order class × assumptions on how both
  interact."
- `LinearOrderedField` no longer exists as a declaration; `Algebra/Order/Field/Defs.lean` is a
  `deprecated_module (since := "2025-10-30")` stub. **But ~149 textual hits for
  `LinearOrderedField` remain** as `section … end` labels and docstrings (e.g.
  `Algebra/QuadraticDiscriminant.lean:119`, `Algebra/Order/ToIntervalMod.lean:1348`).
  Harmless to the compiler, actively misleading to a reader — and to anything learning from
  the corpus.
- **Unmigrated corner**: `LinearOrderedCommMonoidWithZero`/`LinearOrderedCommGroupWithZero`
  (`Order/GroupWithZero/Canonical.lean:41,45`) are still fused megaclasses bundling the order
  in as a parent — while extending the *new* mixins. A literal seam. Same for
  `LinearOrderedAddCommMonoidWithTop`/`…GroupWithTop` (`Order/AddGroupWithTop.lean:36,46`) and
  `ConditionallyCompleteLinearOrderedField` (`Order/CompleteField.lean:58`). There is no
  `IsOrderedGroupWithZero`.
- `Order/GroupWithZero/Unbundled/{Basic,Defs,OrderIso}.lean` are
  `deprecated_module (since := "2026-06-09")` — about six weeks before this checkout. This
  area is moving right now.
- **The mixins aren't orthogonal yet.** `IsOrderedRing` requires `[Semiring R]` despite the
  name, and its docstring says "An ordered semiring". Both it and `IsOrderedMonoid` carry the
  identical standing comment `-- TODO: assume weaker typeclasses`
  (`Order/Monoid/Defs.lean:24`, `Order/Ring/Defs.lean:67`). `IsOrderedMonoid` declares *both*
  `mul_le_mul_left` and `mul_le_mul_right`, the second defaulted from `mul_comm` —
  redundancy in the field list because of commutativity it shouldn't have needed. And
  `IsOrderedCancelMonoid` fuses two supposedly independent axes into one name.

**[speculation]** The whole thing reads as one multi-year migration — "Prop-only axes should
be mixins, data-carrying ones must be structures" — executed corner by corner as each
maintainer got to it. Order/Ring finished; Order/GroupWithZero and Order/WithTop not;
cancel-with-zero started eight months ago; `Comm` too load-bearing to move so it got a
parallel mixin instead. The source never states this as a program: `HierarchyDesign.lean`
still describes the *old* policy as current, and the TODOs are scattered per-file. **That
absence of a stated program is itself the finding** — nothing in mathlib lets a contributor
predict which form a new class should take.

### 4.7 Non-mathematical levers used as design tools

- **Declaration order in the file is semantic.** `Algebra/Ring/Defs.lean:104-116`:
  *"It is not currently possible to adjust priorities by hand (see leanprover/lean4#2115).
  Instead, the last declared instance is used, so we make sure that `Semiring` is declared
  after `NonAssocRing`."*
- `library_note «lower cancel priority»` (`Group/Defs.lean:305`) lowers
  `LeftCancelSemigroup.toSemigroup` to priority 75 *"to avoid expensive checks involving
  bundling and unbundling with the `IsDomain` class"* — the bundled/unbundled coexistence has
  a measured cost paid in priority hacks.
- `@[instance 75]` / `attribute [instance 150]` sprinkles throughout.
- `HasDistribNeg` (`Ring/Defs.lean:276`) restates what `NonUnitalNonAssocRing` already implies
  (instance right there at :342), existing purely so submonoids containing `-1` get the lemmas
  without the additive structure. Same fact, two representations, with a stated reason.

---

## 5. Redundancy across the object/morphism boundary

Read directly for this study; not covered by the sub-surveys above.

### 5.1 Every hom is defined twice — as a structure *and* as a class

`Algebra/Group/Hom/Defs.lean` pairs each bundled hom with a `…Class` Prop mixin over
`FunLike`: `ZeroHom`/`ZeroHomClass` (:85/:95), `AddHom`/`AddHomClass` (:114/:126),
`AddMonoidHom`/`AddMonoidHomClass` (:144/:158), and the multiplicative mirrors
(:177/:187, :294/:308, :366/:378). Same in `Algebra/Ring/Hom/Defs.lean`:
`NonUnitalRingHom`/`NonUnitalRingHomClass` (:61/:79), `RingHom`/`RingHomClass` (:296/:326).

So the ×2 from `to_additive` (§3) compounds with a ×2 from bundled-vs-unbundled. Every
morphism notion in the library exists in four spellings.

### 5.2 Inheritance edges that exist for cosmetics

`Algebra/Ring/Hom/Defs.lean:292-294`:

> This extends from both `MonoidHom` and `MonoidWithZeroHom` **in order to put the fields in a
> sensible order**, even though `MonoidWithZeroHom` already extends `MonoidHom`.

`RingHom` accordingly `extends α →* β, α →+ β, α →ₙ+* β, α →*₀ β` — a redundant parent purely
for field ordering. `RingHomClass` (:326) repeats the same redundant extension with the same
comment.

### 5.3 The morphism hierarchy doesn't mirror the object hierarchy

`Algebra/Ring/Hom/Defs.lean:36-37`: *"There is no `SemiringHom` — the idea is that `RingHom` is
used."* Objects distinguish `Semiring`/`Ring`; morphisms collapse them. Likewise there is no
`GroupHom` (monoid homs between groups are automatically group homs) and no `FieldHom`. Where
the collapse is *mathematically* justified (group homs) it's the same shape as where it's
merely convenient (semiring homs), and nothing in the naming distinguishes the two cases.

### 5.4 `Algebra` carries two encodings of itself, forever

`Algebra/Algebra/Defs.lean:~95`:
```
class Algebra (R A) [CommSemiring R] [Semiring A] extends SMul R A where
  algebraMap (R) (A) : R →+* A
  commutes' : ∀ r x, algebraMap r * x = x * algebraMap r
  smul_def' : ∀ r x, r • x = algebraMap r * x
```
Both the action and the ring hom are data; `smul_def'` is the compatibility field. The module
doc (:36-80) lays out two equivalent formulations (`Algebra R A` vs
`Module R A` + `SMulCommClass R A A` + `IsScalarTower R A A`) and notes:

> The first approach implies the second via typeclass search; so any lemma stated with the
> second set of arguments will automatically apply to the first set. **Typeclass search does
> not know that the second approach implies the first**, but this can be shown with
> [`Algebra.ofModule`].

An equivalence that the system can only traverse in one direction, closed with a style edict:
*"You should always use the first approach […] and mimic the second approach only when you need
to weaken a condition."*

### 5.5 The action tower's compatibility mixins are themselves a symptom

`Algebra/Group/Action/Defs.lean` needs `SMulCommClass` (:148), `IsScalarTower` (:210),
`SMulDistribClass` (:229), `IsCentralScalar` (:245) — Prop mixins whose only job is to say
that separately-declared actions agree. They exist because each action is independent data
rather than derived. Their additive mirrors are named inconsistently: `VAddCommClass` (:142)
mirrors `SMulCommClass` fine, but `IsScalarTower`'s mirror is `VAddAssocClass` (:202) — a
different word entirely.

And the zero-side of the action tower has **no additive mirror at all**: `SMulZeroClass` (:50),
`SMulWithZero` (:116), `MulActionWithZero` (:185), `DistribSMul` (:270), `DistribMulAction`
(:346) in `Algebra/GroupWithZero/Action/Defs.lean` — zero `to_additive` in that file, and
grepping confirms no `VAddZeroClass`/`DistribVAdd`/`AddActionWithZero` exist. Meanwhile
`MulDistribMulAction` (:628) *does* have a hand-written mirror `AddDistribAddAction` (:640)
in `Group/Action/Defs.lean`. Which corners of the action square get duals is not principled.

### 5.6 `Module` collapsed a distinction for engineering reasons

`Algebra/Module/Defs.lean:24-31`:

> In typical mathematical usage, our definition of `Module` corresponds to "semimodule" […]
> In older versions of mathlib3, we had separate abbreviations for semimodules and vector
> spaces. **This caused inference issues in some cases, while not providing any real
> advantages**, so we decided to use a canonical `Module` typeclass throughout.

A mathematical distinction erased because the elaborator struggled with it — the exact mirror
image of §4.4, where a Prop axis got bundled and then needed a second encoding.

---

## 6. The concrete number tower

### 6.1 Nothing falls out of a uniform construction

Each of ℕ/ℤ/ℚ/ℝ is hand-built against its own kernel primitives, and at nearly every rung the
*generic* field is overridden to force defeq with the pre-existing concrete operation:

- `Algebra/Group/Nat/Defs.lean:30,42` — `nsmul m n := m * n`, `npow m n := n ^ m`
- `Algebra/Group/Int/Defs.lean:28,37` — overrides `npow`, `nsmul`, `zsmul`, `sub_eq_add_neg`
- `Algebra/Ring/Int/Defs.lean:28-45` — `natCast := (·)`, `intCast := (·)`,
  `intCast_ofNat _ := rfl`. The generic default is `Int.castDef`
  (`Data/Int/Cast/Defs.lean:32-34`); ℤ overrides it to the identity because the carrier *is* ℤ.
- `Algebra/Ring/Nat.lean:25` — `natCast n := n`, dodging the generic unary `Nat.unaryCast`
- `Algebra/Field/Rat.lean` — supplies `nnqsmul`, `qsmul`, `nnratCast_def`, `ratCast_def`,
  several as `fun _ _ => rfl`. Zero mathematical content.

Asymmetry in miniature: the *same field* costs different amounts per type. ℕ's
`npow_succ _ _ := rfl` is free; ℤ's is `by simp [Int.pow_succ]` because `Int`'s `HPow` doesn't
unfold the same way.

Duplication as **stated policy** — this comment appears verbatim in both
`Algebra/Group/Nat/Defs.lean:53-55` and `Algebra/Group/Int/Defs.lean:55-56`:

> it is better practice to not rely on algebraic order theory to prove purely algebraic
> results on concrete types

And this header appears in five files (`Algebra/Group/Nat/Defs.lean:64`,
`Algebra/Group/Int/Defs.lean:62`, `Algebra/Field/Rat.lean:39`, `Algebra/Ring/Rat.lean:60`,
`Algebra/Order/Ring/Unbundled/Rat.lean:102`):

> ### Extra instances to short-circuit type class resolution

followed by ~8 logically-redundant `instance … := by infer_instance` lines per type, existing
for elaboration speed and to block noncomputable instances arriving via another path.

Layout evidence: the hierarchy is instantiated one file per (type, level) pair — 11 such files
for ℕ, 12 for ℚ, 6 for ℤ. The *same proof shape* is written once per type with no shared
derivation (e.g. `IsAddTorsionFree` via `Nat.mul_left_cancel` for ℕ and
`Int.eq_of_mul_eq_mul_left` for ℤ).

Sizes: `Data/Nat` 85 files / 16020 lines; `Data/Int` 34 / 4239; `Data/Rat` 17 / 2292;
`Data/Real` 12 / 1848; `Data/NNReal` 3 / 1360; `Data/NNRat` 6 / 795;
`Algebra/Order/Nonneg` 6 / 739.

### 6.2 ℕ's kernel privilege, and what it forces

ℕ is a GMP-backed core inductive with `@[extern]` ops, and **every numeral is a `Nat`
literal**: `instOfNatNat` (`Init/Prelude.lean:1275`), `ofNat := n`. `(37 : Nat)` needs no cast.

Everything else routes through `instOfNatAtLeastTwo` (`Data/Nat/Cast/Defs.lean:42-44`), which
defines a numeral ≥2 in `R` as `Nat.cast n`. Consequences, all directly observable:

- A class `Nat.AtLeastTwo` exists (`Data/Nat/Init.lean:425`) **solely because 0 and 1 are
  special-cased via `Zero`/`One`** — 423 mentions across mathlib. So a numeral is three
  different mechanisms depending on its value. Its own docstring admits it's a syntactic hack
  (*"structurally obvious from the syntactic form of `n`"*) and speculates about its
  replacement by an `autoParam` proved `by lia`.
- `no_index (OfNat.ofNat n)` wrapping is needed so `simp` doesn't choke — there's a
  `library_note «no_index around OfNat.ofNat»` (`Data/Nat/Cast/Defs.lean:46-55`) with a Zulip
  link, and an `ofNat(n)` shorthand, 414 uses.
- `Nat.cast_ofNat` (:57) is the load-bearing lemma letting `simp` see back through it, and
  `Nat.cast_two`/`cast_three`/`cast_four` exist as individual `rfl` one-offs (:139-143).
- Core itself notices the leak: `Init/Prelude.lean:2113` needs hand-written `Nat.ctorIdx`
  lemmas for `grind` *"due to the special representation of Nat constructors"*.

ℤ is `inductive Int | ofNat | negSucc` and ℚ is a structure with a coprimality invariant, so
both pay a cast tax ℕ doesn't.

### 6.3 The coercion framework is the maintenance bill

~2500 declarations tagged `@[… norm_cast …]` (two independent greps: 2486 and 2514); 3520
total mentions of `norm_cast`; 889 files mention one of the four casts. Distinct lemma names:
955 `natCast*`, 512 `intCast*`, 161 `ratCast*`, 46 `nnratCast*`, plus the parallel
`Nat.cast_*`/`Int.cast_*`/`Rat.cast_*`/`NNRat.cast_*` families (75/51/34/11) and
`NNReal.coe_*` (40). `cast_add`, `cast_mul`, `cast_sub`, `cast_zero`, `cast_one`, `cast_le`,
`cast_lt`, `cast_inj` all exist as separate near-identical copies per type.

The classifier (`Lean/Meta/Tactic/NormCast.lean:16-28`) sorts every tagged lemma into
elim/move/squash by counting head vs internal coercions.

**Honest nuance** (don't overstate this one): auto-classification essentially always works.
Exactly **two** explicit overrides exist in all of mathlib — `norm_cast move` at
`Data/Finset/Piecewise.lean:45` and `norm_cast squash` at `Data/Int/Cast/Basic.lean:61`. The
zoo is real as a concept; the manual burden is near-nil.

The escape-hatch tactics describe themselves as escapes from §2's fiat choices:
- `zify` (`Mathlib/Tactic/Zify.lean`): *"shift propositions from `Nat` to `Int`. This is often
  useful since `Int` has well-behaved subtraction."*
- `qify`: *"…since ℚ has well-behaved division"*
- `rify`: self-described as the mop-up one.

Sizes: cast-lemma dirs 3398 lines; zify+qify+rify 352; `norm_cast` core (meta 168 + elab 286)
454. ~4200 is a **floor** — the ~2500 tagged lemmas are scattered well outside those dirs.

**Caveat that reshapes this section**: `NatCast` is in Lean core (`Init/Data/Cast.lean`, whose
own comment says it exists so simp has *one* normal form), `IntCast` in core
(`Init/Data/Int/Basic.lean:447`), `RatCast` in **batteries**
(`Batteries/Classes/RatCast.lean`); only `NNRatCast` is mathlib (`Data/Rat/Init.lean:39`). The
classifier, `norm_cast`/`push_cast` and `exact_mod_cast`/`assumption_mod_cast` all live in core
now. The structural *cause* is entirely mathlib's design choice, but "just don't have the
framework" is not a mathlib-local decision.

### 6.4 ℚ≥0 / ℝ≥0: the generic construction exists and both bail out of it

`Algebra/Order/Nonneg/*` (Ring, Field, Lattice, Module, Floor; ~739 lines) builds
`{x : α // 0 ≤ x}` for arbitrary ordered `α`, with `Nonneg.semifield` going through
`Subtype.coe_injective.semifield` — a real generic transfer combinator.

- **NNRat** uses `deriving instance CommSemiring, AddCancelCommMonoid, LinearOrder, Sub,
  Inhabited` (`Data/NNRat/Defs.lean`) — but its `Semifield` instance is hand-rolled in
  `Algebra/Field/Rat.lean` with its own `inv_zero`, `mul_inv_cancel`, `nnratCast_def`,
  `nnqsmul`, `zpow_zero'`, duplicating the shape of ℚ's `Field` instance instead of
  instantiating `Nonneg.semifield`. It then restates a large num/den-specific parallel API
  the generic file structurally cannot provide. Tell at `Data/NNRat/Order.lean:21`:
  *"TODO: `deriving instance OrderedSub for NNRat` doesn't work yet, so we add the instance
  manually"*.
- **NNReal** is more disciplined — derives Semiring/CommSemiring/IsOrderedRing/
  IsStrictOrderedRing from `Nonneg.*` — but deliberately re-does the field layer and says why
  in-file (`Data/NNReal/Defs.lean:109-112`):
  > Redo the `Nonneg.semifield` instance, because this will get unfolded a lot, and ends up
  > inserting the non-reducible defeq `ℝ≥0 = { x // x ≥ 0 }` in places where it needs to be
  > reducible(-with-instances).

  So `Semifield ℝ≥0` goes through `Function.Injective.semifield` against `toReal`, and
  `Inv`/`Div`/`SMul ℚ≥0`/`Pow ℤ` are each hand-declared noncomputable instances (:95-107).

The honest shape isn't "no abstraction exists" — it's "the abstraction exists and doesn't
survive contact with defeq/performance requirements."

### 6.5 ℝ

`structure Real where ofCauchy :: cauchy : CauSeq.Completion.Cauchy (abs : ℚ → ℚ)`
(`Data/Real/Basic.lean`). Instances are *not* mechanically lifted: each op is a
`private irreducible_def` pattern-matching the constructor (see §1.4), each needing a paired
unwrapping lemma; `CommRing ℝ`'s axioms are proved individually via
`apply ext_cauchy; simp [cauchy_add, …]` rather than any `Function.Surjective.commRing`-style
transfer (unlike NNReal, which *does* use the injective combinator); `LinearOrder ℝ` re-proves
everything by `Real.ind_mk` down to `CauSeq.le_total`; `Field ℝ` hand-supplies
`mul_inv_cancel`, `inv_zero` and the same four `nnqsmul`/`qsmul`/`nnratCast_def`/`ratCast_def`
fields ℚ had, proved independently.

**Direct answer to "is ℝ's ordered-field API shared with ℚ or duplicated":** the *interface* is
genuinely shared — both land as `Field` + `LinearOrder` + `IsStrictOrderedRing`, so every
downstream ordered-field lemma applies to both. The *construction* shares nothing: ℝ's
instances are a from-scratch re-derivation, structurally parallel to ℚ's but proved against
Cauchy wrappers instead of num/den. No proof terms, no transfer combinator, nothing shared.

### 6.6 The punchline: mathlib has the uniform characterisations and builds nothing from them

- `RingTheory/Localization/FractionRing.lean:65` — `instance Rat.isFractionRing : IsFractionRing ℤ ℚ`,
  proved **after the fact**, and the proof destructures `⟨n, d, hd, h⟩`, i.e. the raw structure
  fields. ℚ is not *defined* as a localization; the universal property is retrofitted.
- `Algebra/Order/CompleteField.lean` (367 lines) has the full uniqueness story — `cutMap`,
  `inducedMap`, `inducedOrderRingIso`, `uniqueOrderRingHom`, `uniqueOrderRingIso` between any
  two conditionally-complete linearly-ordered fields. ℝ is never defined by this; it's a
  downstream consequence of the Cauchy construction. And the bundled axiomatisation
  `ConditionallyCompleteLinearOrderedField` (:58) is itself `@[deprecated]` (since 2026-02-23).
- The loop is **explicitly refused**: `Algebra/Order/Archimedean/Real/Hom.lean:27` —
  *"We intentionally do not define instance `Unique (α →+*o ℝ)` to avoid instance diamonds."*
  The canonicity of ℝ cannot be registered as an instance, because the data-in-structures
  design would make it collide.

So the ad-hocness isn't ignorance of the clean story. Data-carrying structures + a
kernel-privileged ℕ + fiat totality together make the clean story unusable as a *definition*,
and each level pays for that with its own instance block, its own defeq overrides, and its
slice of a ~2500-lemma cast corpus.

---

## 7. Summary: where the impurity actually comes from

Four generators, roughly independent:

1. **Definitional equality is observable.** Propositionally-determined data must be stored as
   fields because the kernel can't see it's determined. This generates `npow`/`zpow`/`div`,
   every cast field, `Algebra.smul_def'`, `Module ℕ`'s subsingleton repair, and the
   per-concrete-type override blocks in §6.1. mathlib proves the redundancy itself in
   `Algebra/Group/Ext.lean`.
2. **Totality by fiat.** Making `⁻¹`, `-` on ℕ, `/`, `%` total requires picking junk values.
   `inv_zero` is then an *axiom of the class*, the choice leaks into `ratCast` failing to be a
   ring hom in char p, and ℤ ends up with four division conventions and ~500 mirrored lemmas.
3. **Notation mistaken for structure.** mul vs add is a naming convention, not a duality. The
   machinery built on that premise can't generate structures at all (so every class is typed
   twice), isn't an involution (the `isDual := false` flag), runs as a chain through
   `Pow → SMul → VAdd`, and has produced *invented* multiplicative concepts (`mabs`,
   `oneLePart`, `IsSquare`, `CanonicallyOrderedMul`) whose only purpose is to be preimages.
   This is the clearest case of machinery *creating* ad-hoc structure rather than removing it.
4. **Demand-driven growth with no stated design rule.** `HierarchyDesign.lean` says classes get
   added when someone needs them, and describes a policy (extends, not mixins) that half the
   library has already migrated away from. The result is some complete products, some
   unjustified holes, inconsistent representation *within* single families, half-finished
   migrations with live TODOs, and dead vocabulary (`LinearOrderedField`) surviving in ~149
   section headers after the declaration was deleted.

The most concentrated single artifact, if you want one thing to point at: **`Field` carries
`ratCast`, `nnratCast`, `qsmul`, `nnqsmul` as data**, and mathlib's own docstring says it's
because of one instance and one special case (`K = ℚ`). That's generator 1 and generator 2
compounding, visible in four fields, in the definition of the most basic object in the subject.

---

## Appendix: caveats and gaps

- **[speculation]**, carried from the sub-studies: the causal readings in §3.4/§3.5, the
  "one long migration" story in §4.6, the framing of `inv_zero` as a different failure kind
  than `npow` (§2), the claim that `Module`'s `add_smul`/`zero_smul` are ordinary axioms
  rather than diamond-avoidance (no comment found either way), and the pre-2024
  `EuclideanDomain`/`HDiv` clash (§2, explicitly unverified — `git log --follow` doesn't
  reach it).
- Crude greps, not censuses: the `DivisionMonoid` vs `SubtractionMonoid` instance-count ratio
  (§3.5 area), the per-directory declaration counts in §3.4 (line-initial greps, undercount
  indented decls).
- Not covered at all: `Algebra/Order/Field/`, `Order/BigOperators/`, `Order/Module/`, the
  `Pointwise` subtrees, category-theoretic structure (`MonCat` etc.), and everything above
  commutative algebra.
- Not checked: whether the `norm_cast` classifier originated in mathlib and was upstreamed,
  vs was always core.
