# mathlib study: order theory

Where the asymmetry, ad-hoc structure and undetermined choices in mathlib's order
hierarchy come from.

Source read: `langlands/.lake/packages/mathlib`, rev `520045ab14e26149ee970e2e617ca04b09bde5d6`
(2026-07-23, toolchain v4.32.1). All paths below are relative to that checkout's
`Mathlib/` unless stated otherwise. Line numbers are from this revision.

Anything not directly read is marked **[speculation]**.

---

## 0. The single biggest fact: duality is a *tactic*, not a structure

Mathlib does not obtain order duality from a mathematical mechanism. It obtains it
from a syntactic term-rewriting attribute, `@[to_dual]`, cloned from `@[to_additive]`.

- `Tactic/Translate/ToDual.lean` (Jovan Gerbscheid, 2025), 305 lines, sharing
  `Tactic/Translate/Core.lean` (1310 lines) with `to_additive`.
- `Tactic/ToDual.lean` bootstraps it: `attribute [to_dual self (reorder := 3 4)] LE.le LT.lt GE.ge GT.gt`.

It works by rewriting a declaration's term, renaming identifiers by a token table
(`sup`↔`inf`, `top`↔`bot`, `min`↔`max`, …) and permuting argument positions.

Two limitations are documented in its own header (`Tactic/Translate/ToDual.lean:13-27`,
and the attribute docstring at `:44-45`):

1. **It translates theorems and defs "but not inductive types and structures."**
   So every *class* in the hierarchy that has a dual must be written out twice by
   hand. `@[to_dual]` on a class only *registers* the pairing; it does not generate it.
2. **A constant can have only one dual.** The header calls this out with the exact
   example that matters: `Monotone f` is self-dual if you dualise domain *and*
   codomain, but dual to `Antitone f` if you dualise only one. The system cannot
   express both, so one is picked and the other is hand-written.

### Coverage is a ragged frontier

`to_dual` is young. Counts over this revision:

| | files using it |
|---|---|
| `Mathlib/Order/` | 85 of 312 |
| all of `Mathlib/` | 145 of 8264 |
| `to_additive`, for comparison | 668 files |

Per-file, counting `theorem`/`lemma` declarations against `to_dual` occurrences,
the split inside `Order/` is stark:

*Converted*: `CompleteLattice/Basic.lean` (164 lemmas / 154 tags), `WithBot.lean`
(141/174), `Basic.lean` (129/140), `Lattice.lean` (108/115), `Interval/Set/Basic.lean`
(149/144), `Bounds/Basic.lean` (160/108), `SuccPred/Basic.lean` (109/122),
`Cover.lean` (129/98), `Minimal.lean` (87/68).

*Untouched*: `Interval/Finset/Basic.lean` (236/0), `Heyting/Basic.lean` (193/4),
`LiminfLimsup.lean` (179/0), `SymmDiff.lean` (153/0), `Atoms.lean` (134/0),
`BooleanAlgebra/Basic.lean` (102/0), `RelIso/Basic.lean` (99/0), `Sublattice.lean`
(92/0), `Bounded.lean` (79/0), `ConditionallyCompleteLattice/Indexed.lean` (110/0),
`Monotone/Monovary.lean` (88/0).

So the same library contains, side by side, subtheories where duality is mechanical
and subtheories where it is two hand-maintained copies. **The asymmetry is not in the
mathematics; it is in how far a 2025 refactor has swept.**

`Order/` also contains 105 occurrences of `to_dual existing` — each one is a place
where the dual *was written out by hand* and the tool is merely told the two
declarations correspond. And 289 occurrences of `to_dual self`, where the entire
mathematical content of self-duality is an argument permutation (`(reorder := ...)`).

---

## 1. Two designs for the same problem, both present

Mathlib contains two incompatible idioms for handling a duality, and the choice
between them looks historical rather than principled.

**(a) Parametrise by the relation — self-dualising, no twin needed.**

- `Order/Directed.lean:144` — `class IsDirected (α) (r : α → α → Prop)`. One class;
  `IsDirectedOrder` (`:150`) is the `≤` specialisation and its dual is a one-line
  `abbrev`.
- `Order/Disjoint.lean:48` — `def Disjoint (a b : α) : Prop := ∀ ⦃x⦄, x ≤ a → x ≤ b → x ≤ ⊥`.
  The docstring (`:41-47`) explicitly says it is defined *without* reference to `⊓`
  so it works where infima are not unique. Its dual `Codisjoint` is generated.
- `Order/PFilter.lean:45` — `structure PFilter (P) where dual : Ideal Pᵒᵈ`.
  The filter theory *is* the ideal theory, by construction, in one field.

**(b) Write the dual out as a separate object.**

- `Order/Lattice.lean:67` and `:81` — `SemilatticeSup` and `SemilatticeInf` are two
  independent 5-field classes with mirrored text.
- `Order/Defs/Unbundled.lean:324` and `:333` — `UpperSet` and `LowerSet` are two
  independent structures.
- `Order/Heyting/Basic.lean:139/149` and `:155/163` — `GeneralizedHeytingAlgebra` /
  `GeneralizedCoheytingAlgebra`, `HeytingAlgebra` / `CoheytingAlgebra`.

Design (b) is forced for classes by limitation 1 above. But `PFilter` shows (a) was
available and chosen elsewhere for the *same shape* of problem. Compare `PFilter`
(one field, defined as the dual) against `UpperSet`/`LowerSet` (full duplication) —
these are the same situation solved two different ways in one library.

And note the cost of (b) escaping into the *whole* library: `Order/Filter/` is a
second, completely independent development of a theory that
`Order/PFilter.lean:21-22` openly states is the same object:
"for any type `α`, `Filter α` represents the same mathematical object as
`PFilter (Set α)`." `Order/Filter/Basic.lean` alone is 250 lemmas.

---

## 2. Conventions that were picked arbitrarily

### `≤`/`<` over `≥`/`>`, justified by tooling

`Order/Basic.lean:39-41`, verbatim:

> `≤` and `<` are highly favored over `≥` and `>` in mathlib. The reason is that we can
> formulate all lemmas using `≤`/`<`, and `rw` has trouble unifying `≤` and `≥`. Hence
> choosing one direction spares us useless duplication.

The justification is an elaborator limitation, not mathematics. The convention then
*propagates*: every `gt`/`ge` lemma that does exist is an alias
(`Order/Defs/PartialOrder.lean:72-73, 86-87`), and the four `≥`-flavoured `Trans`
instances exist only because "otherwise `calc` gets confused"
(`Order/Defs/PartialOrder.lean:130-139`).

### Which distributivity law is *the* axiom

`Order/Lattice.lean:469-482`. The docstring says a distributive lattice "satisfies any
of four equivalent distributive properties" and then: "The definition here chooses
`le_sup_inf`". The other three are theorems, and `DistribLattice.ofInfSupLe`
(`:537`) exists purely to let you supply the dual one instead — implemented by
round-tripping through `OrderDual`.

### `⊔`/`⊓` vs `max`/`min` is a *printing* decision

`Order/Notation.lean:69-79`: `⊔` and `⊓` are macros expanding to `Max.max` and
`Min.min`. There is no separate `Sup`/`Inf` operation at all. Which glyph you see is
decided at pretty-print time by `delabSup`/`delabInf` (`:114-142`), which run a
`isDefEq` check to ask whether the `Max` instance came from a `LinearOrder`
(`hasLinearOrder`, `:98-112`). Same operation, two notations, discriminated by a
heuristic in the delaborator.

### `UpperSet` is ordered by reverse inclusion, `LowerSet` by inclusion

`Order/UpperLower/CompleteLattice.lean:92` builds `UpperSet`'s order through
`toDual.injective.comp SetLike.coe_injective`, `:105` builds `LowerSet`'s through
plain `SetLike.coe_injective`. Consequences at `:122`
(`coe_subset_coe : ↑s ⊆ ↑t ↔ t ≤ s`), `:137` (`↑s = univ ↔ s = ⊥`) and `:140`
(`↑s = ∅ ↔ s = ⊤`). So on `UpperSet`, `⊥` is everything and `⊤` is nothing. The
choice makes the two types dual *to each other*, at the cost of one of them
inverting the reader's set-theoretic intuition.

### `Filter` is ordered by reverse inclusion

`Order/Filter/Defs.lean:182-189`: `f ≤ g ↔ ∀ U ∈ g, U ∈ f`. Same trade as above,
library-wide, for the most-used order instance in analysis.

### Products get the pointwise order; lex is exiled to a synonym

`Order/Basic.lean:882` gives `α × β` the componentwise `≤`, and the lexicographic
order lives on the type synonym `α ×ₗ β` (`:870-875`). Defensible, but undetermined:
nothing in the mathematics picks one.

---

## 3. Data that could be derived, kept as data

The core classes carry redundant fields, deliberately, to control definitional
equality. This is the purest form of "ad-hoc structure" in the hierarchy.

**`Preorder`** (`Order/Defs/PartialOrder.lean:46-50`) has `lt` as a *field* with a
default of `fun a b => a ≤ b ∧ ¬b ≤ a`, plus a coherence field
`lt_iff_le_not_ge` proving the override agrees. The docstring says why:
"You can override this definition to set a better def-eq."

**`LinearOrder`** (`Order/Defs/LinearOrder.lean:61-79`) is worse. Beyond
`PartialOrder` and `le_total` it carries **five** derivable data fields —
`min`, `max`, `compare`, `toDecidableEq`, `toDecidableLT` (only `toDecidableLE` is
genuinely needed) — each with a default, plus **three** coherence proof fields
(`min_def`, `max_def`, `compare_eq_compareOfLessAndEq`) whose whole job is to pin the
override back to the canonical value.

So `LinearOrder` = 1 real axiom + 1 real data field + 5 redundant data fields +
3 redundant proof fields. Every instance either accepts junk defaults or restates
the same information twice.

The cost shows immediately in `OrderDual.instLinearOrder`
(`Order/OrderDual.lean:88-97`): it has to supply `min_def := max_def'`,
`max_def := min_def'` and hand-prove `compare_eq_compareOfLessAndEq` by `simp`. A
structurally dual object needs a seven-line hand-written instance.

**`CompleteLattice`** (`Order/CompleteLattice/Defs.lean:137`) extends
`Lattice`, `CompleteSemilatticeSup`, `CompleteSemilatticeInf`, `BoundedOrder` — so
`sup`, `inf`, `sSup`, `sInf`, `top`, `bot` are all data fields, and all but one are
derivable. `completeLatticeOfInf` (`:166-185`) demonstrates it by deriving every
other field from `sInf`: `bot := sInf univ`, `top := sInf ∅`,
`sup a b := sInf {x | a ≤ x ∧ b ≤ x}`, `sSup s := sInf (upperBounds s)`. The doc
above it (`:151-153`) says why it is not used as the definition: "Usually this
constructor provides poor definitional equalities. If other fields are known
explicitly, they should be provided."

The redundancy is not uniformly tolerated, though — there has been cleanup. The
order axiom is now a *single* field `isLUB_sSup : ∀ s, IsLUB s (sSup s)`
(`Order/CompleteLattice/Defs.lean:62`); the old `le_sSup`/`sSup_le` pair are now
theorems (`:83, 87`).

**`LocallyFiniteOrder`** (`Order/Interval/Finset/Defs.lean:108-124`) carries four
data fields — `finsetIcc`, `finsetIco`, `finsetIoc`, `finsetIoo` — plus four
membership axioms, though `LocallyFiniteOrder.ofIcc` (`:174-179`) derives the other
three from `finsetIcc` by filtering. Its bounded variants
`LocallyFiniteOrderTop` (`:146`) and `LocallyFiniteOrderBot` (`:159`) are two
hand-written classes, and `Order/Interval/Finset/Basic.lean` (236 lemmas) has zero
`to_dual`.

**Counter-example, showing the other choice is possible:** `Filter` derives its
`sInf` from `sSup` — `Order/Filter/Defs.lean:199-203`,
`protected def Filter.sInf (s) := sSup (lowerBounds s)`. It is then marked
`@[irreducible]` "so that Lean doesn't try to unfold it when unifying expressions"
(`:197-198`). Derived, then frozen — the same defeq anxiety, handled differently.

---

## 4. Names that break duality outright

A name-rewriting duality tactic can only work when the dual concepts have dual
*names*. Several of mathlib's do not, which is why whole files have zero `to_dual`
coverage:

| concept | dual | dual name? |
|---|---|---|
| `himp` `⇨` | `sdiff` `\` | no |
| `compl` `ᶜ` | `hnot` `￢` | no |
| `symmDiff` `∆` | `bihimp` `⇔` | no |
| `sup` | `inf` | yes |
| `top` | `bot` | yes |
| `Disjoint` | `Codisjoint` | yes |

`Order/Notation.lean:152-157` even documents the `compl`/`hnot` pair as the two
pseudo-complements ("the former underestimates, the latter overestimates"), i.e. as
genuinely dual — but the names share nothing.

Result: `Heyting/Basic.lean` (193 lemmas, 4 tags) and `SymmDiff.lean` (153 lemmas,
0 tags) are hand-duplicated end to end. Example unpaired names from `Heyting/Basic.lean`:
`sup_sdiff_self`, `inf_himp_self`, `sdiff_sup_cancel`, `himp_inf_himp_cancel`,
`gc_sdiff_sup`, `gc_inf_himp`, `compl_sup_distrib`, `hnot_inf_distrib`,
`sdiff_le_inf_hnot`, `le_hnot_inf_hnot`. Each is one half of a pair whose other half
is a separate hand-written proof.

A second instance of the same failure: `Set.iUnion` / `Set.iInter` / `Set.sUnion` /
`Set.sInter` are *literal aliases* — `Order/SetNotation.lean:149-171`:
`def iUnion (s : ι → Set α) : Set α := iSup s`, `def sUnion (S) := sSup S` — with
their own notation, their own delaborators, and their own multi-hundred-lemma
library parallel to the `iSup`/`sSup` one.

---

## 5. Three parallel order hierarchies

Mathlib currently maintains, simultaneously:

1. **Bundled**: `Preorder` / `PartialOrder` / `LinearOrder` / `SemilatticeSup` / …
2. **Unbundled, relation-parametrised**: `IsTrans`, `IsStrictOrder`, `IsWellOrder`,
   `IsPreorder`, `IsPartialOrder`, `IsLinearOrder`, `IsStrictWeakOrder`,
   `IsOrderConnected` … in `Order/Defs/Unbundled.lean` and `Order/RelClasses.lean`.
   Most of the *atomic* ones are now dead: `IsIrrefl`, `IsRefl`, `IsSymm`, `IsAsymm`,
   `IsAntisymm`, `IsTotal`, `IsTrichotomous` are `@[deprecated] abbrev`s onto `Std.*`
   (`Defs/Unbundled.lean:28-93`, dated 2025-12-22 → 2026-01-24), as are the bare
   predicates `Reflexive`/`Symmetric`/`Transitive`/`Irreflexive`/`AntiSymmetric`/`Total`
   (`:217-239`). The one survivor is `IsTrans` (`:51`), with glue instances both ways
   at `:54-58`, because core has no unary `Std.Trans`, only heterogeneous
   `Trans r r r`.
3. **Std's**, inherited from core/Batteries: `Std.IsPreorder`, `Std.IsPartialOrder`,
   `Std.IsLinearOrder`, `Std.LawfulOrderLT`, `Std.LawfulOrderOrd`, `Std.TransOrd`, …

The bundled classes emit bridge instances into (3) inline
(`Order/Defs/PartialOrder.lean:54-59, 183-184`, `Order/Defs/LinearOrder.lean:89-90`),
and there is an entire file, `Order/Std.lean`, whose only purpose is converting (3)
into (1). Its implementation notes (`:33-50`) describe a scheme of
`OfStdArgs` structures full of autoparam tactic scripts that "prioritize existing
instances if they exist, to prevent diamonds, and in such cases require extra `Prop`
typeclasses to ensure everyone agrees on the order."

That paragraph is a good summary of the whole problem: the same mathematical notion
exists three times, so correctness becomes a question of getting three
representations to *agree*.

Mathlib's own `Order/README.md` closes with: "The above is still very much a vision.
We need to sort the content of existing files into those order hierarchy subfolders."

**The bridge is one-directional.** Bundled → unbundled is total: `RelClasses.lean:562-659`
exports every bundled class's full shadow for both `≤` and `<`, each separately
`to_dual`'d. Unbundled → bundled is neither instances nor total — only
`partialOrderOfSO` (`:82`) and `linearOrderOfSTO` (`:103`), both `abbrev`, both
starting from the *strict* side. There is no `preorderOfIsPreorder`.

Where they do not connect at all:

- `IsStrictWeakOrder` and `IsOrderConnected` have no bundled counterpart.
  Order-connectedness is the constructive-reals substitute for totality
  (docstring `RelClasses.lean:123-126`) and is simply unsayable in
  `Preorder`/`PartialOrder`/`LinearOrder`.
- Core splits `Std.IsLinearPreorder` and `Std.IsLinearOrder`
  (`Init/Data/Order/Classes.lean:71, 79`); Mathlib has no `LinearPreorder`, and
  `Std.IsLinearPreorder` gets no mathlib bridge instance
  (`Defs/LinearOrder.lean:89` supplies only `Std.IsLinearOrder`).
- `Std.Trichotomous` is defined *negatively* (`Init/Core.lean:2593`:
  `trichotomous : ¬r a b → ¬r b a → a = b`); the familiar disjunction is a theorem
  proved with `Classical.em`. Under the negative reading `Std.Trichotomous (· ≤ ·)`
  is meaningful, which is why `instTrichotomousLe` (`RelClasses.lean:626`) exists at
  all, proved by `inferInstance`.

`RelClasses.lean:30-119` is a graveyard of the previous mechanism: eleven
`Std.Refl.swap`, `IsTrans.swap`, `IsPartialOrder.swap`, … all
`@[deprecated inferInstance (since := "2026-04-28")]` with body `inferInstance`.
`swap` used to carry the weight that `αᵒᵈ` and `to_dual` now carry.

`Order/Basic.lean:732-820` shows the price of §3's redundant fields: because `min`,
`max` and `compare` are overridable data, there are **four** `LinearOrder` transfer
constructors — `lift`, `lift'`, `liftWithOrd`, `liftWithOrd'`.

---

## 6. WithBot / WithTop

`WithBot α := Option α` (`Order/TypeTags.lean:21-22`); `WithTop` is `to_dual`-generated
from it, so it is a *separate* opaque constant, not `WithBot αᵒᵈ`.

The *order* on it, however, does go through the dual:
`Order/WithBot.lean:329` defines `WithTop.instLE` as
`WithBot.LE (α := αᵒᵈ) b a`, to preserve a definitional equality. Directly above it,
`:303-305`, sits a live TODO questioning exactly that: "do we really need to preserve
the def-eq between `LE` on `WithBot` and `WithTop` moving forward?", with a Zulip link.
The one place `αᵒᵈ` is load-bearing is the one place the authors are unsure about it.

What the tactic could not carry, and so is hand-written:

- The `WithBot.LE` / `WithBot.LT` inductives (`:312`, `:349`) have no `WithTop` twin at all.
- Ten `to_dual existing` in this file — dual instance written out longhand, tool only
  informed: `semilatticeInf` (`:673`), `semilatticeSup` (`:691`), `lattice` (`:708`),
  `distribLattice` (`:716`), `linearOrder` (`:747`), `denselyOrdered_iff` (`:777`).
- Five pairs with no duality link at all, plain copy-paste: `total_le` (`:737`/`:740`),
  `trichotomous.lt` (`:792`/`:797`), `IsWellOrder.lt` (`:803`/`:807`),
  `trichotomous.gt` (`:810`/`:815`), `IsWellOrder.gt` (`:821`/`:825`).

An asymmetry *inside* the same type: `WithBot.semilatticeSup` (`:661-667`) is a
hand-written four-case match, carrying the comment that it is "`Option.merge`, but
with the right defeq when unfolding", while `WithBot.semilatticeInf` (`:685`) is just
`.map₂ (· ⊓ ·)`. Sup and inf on one type use different implementation strategies for
defeq reasons — and each dual copy inherits that strategy.

`Option` leaks into the interface: `WithBot.some` (`TypeTags.lean:41`), the `Repr`
instances matching `none`/`some` (`:24-35`), `none_eq_bot` / `some_eq_coe`
(`WithBot.lean:63, 67`), and `map_eq_some_iff` / `some_eq_map_iff` (`:127, 131`)
which put `.some` in the *statement* of a `WithBot` lemma.

`Order/WithBotTop.lean:23-24` is a dead dual: `@[to_dual] abbrev WithBotTop := WithBot (WithTop ι)`
generates the name `WithTopBot`, but nothing else in the file is dualised
(`.coe`, `coe_injective`, `rec`, `coe_le_coe`, `coe_strictMono`, `:27-77`), so
`WithTopBot` exists with no API.

`Order/Bounded.lean` — 79 theorems, zero `to_dual` — enumerates
Bounded × Unbounded × {`≤`,`<`,`≥`,`>`} × interval shapes by hand. It has both gaps
and name damage on the dual half: `unbounded_ge_iff_unbounded_inter_ge` (`:357`)
does not match the shape of `unbounded_le_inter_le` (`:297`); `unbounded_inter_ge`
(`:376`) lost its `gt_` prefix entirely; and the "Unbounded intervals" section
(`:240-254`) covers only `≤`/`<` with `SemilatticeSup`, with no `≥`/`>` dual — twenty
lines before the file starts using the `αᵒᵈ` trick anyway.

One clean one-sided lemma: `eq_bot_of_minimal` (`Order/BoundedOrder/Basic.lean:254`)
has no `eq_top_of_maximal` anywhere in Mathlib.

---

## 7. The morphism zoo

The bundling is inconsistent at the root. `OrderEmbedding` (`↪o`) and `OrderIso`
(`≃o`) are `abbrev`s for `RelEmbedding`/`RelIso` at `≤` (`Order/Hom/Basic.lean:93, 105`),
but `OrderHom` (`→o`) is its own `structure` with a `monotone'` field (`:82`), *not*
`RelHom (≤) (≤)`. They are bridged by an explicit `OrderHom.equivRelHom` (`:290`)
that exists only because they are not defeq.

The class layer repeats the split: `OrderHomClass` is an abbrev for `RelHomClass`
(`:122`), `OrderIsoClass` is a real class (`:130`), and **there is no
`OrderEmbeddingClass`** — embeddings route through `EmbeddingLike`. Mathlib cites
that gap itself as a cause of duplication: the comment
`-- TODO: this would follow immediately if we had a RelEmbeddingClass` appears
verbatim four times (`Order/InitialSeg.lean:586, 591, 651, 656`), guarding an API
block written twice, for `InitialSeg` (`:576-635`) and `PrincipalSeg` (`:640-684`),
where every `PrincipalSeg` copy is literally `(f : α ≤i β).thing`.

Also in `RelIso/Basic.lean`: `RelHom.map_rel'` is `r a b → s (f a) (f b)` (`:50`)
while `RelEmbedding.map_rel_iff'` is `s (f a) (f b) ↔ r a b` (`:200`) — the direction
is flipped, so `toRelHom` needs `.mpr` (`:214`) and every class instance is an
`Iff.mpr` (`:229, 585`). Downstream, `RelHomClass.acc`/`wellFounded`/`isWellFounded`
(`:87, 94, 97`) and `RelEmbedding.acc`/`wellFounded`/`isWellFounded` (`:371, 378, 381`)
are separately re-proved by near-identical inductions, even though an embedding *is*
a `RelHomClass`.

Which of the zoo are real and which are rebundlings:

- **Pure transports** (dual generated, no content): `BotHom` ← `TopHom`
  (`Hom/Bounded.lean:46`), `InfHom` ← `SupHom` (`Hom/Lattice.lean:52`),
  `InfTopHom` ← `SupBotHom` (`Hom/BoundedLattice.lean:49`),
  `sInfHom` ← `sSupHom` (`Hom/CompleteLattice.lean:55`).
- **Self-dual, where the whole content is an argument permutation**: `LatticeHom`,
  `BoundedOrderHom`, `BoundedLatticeHom`, `CompleteLatticeHom` — all
  `to_dual self (reorder := ...)` (`Hom/Bounded.lean:61`,
  `Hom/BoundedLattice.lean:61, 94`).
- **Genuinely distinct**: `OrderHom` vs `SupHom`; `sSupHom` vs `SupHom`; `FrameHom`
  (a frame is honestly not self-dual, so its missing dual is mathematics, not a gap).

Inconsistencies that a symmetric design would not have:

- `LatticeHom extends SupHom, InfHom` (`Hom/Lattice.lean:65`) but
  `CompleteLatticeHom extends sInfHom, sSupHom` (`Hom/CompleteLattice.lean:71`) —
  opposite primary sides, in a file that defines `sSupHom` first. And
  `BoundedLatticeHom extends LatticeHom, InfTopHom, SupBotHom`
  (`Hom/BoundedLattice.lean:57`) is inf-first, opposite to its own parent.
- `.dual` is bundled at three different strengths for no stated reason: a bare
  function for `OrderEmbedding.dual` (`Hom/Basic.lean:654`) and `OrderIso.dual`
  (`:1209`), with no lemmas at all; an `Equiv` for nine others (`OrderHom` `:501`,
  `TopHom` `Bounded:478`, `BoundedOrderHom` `:510`, `SupHom` `Lattice:527`,
  `LatticeHom` `:558`, `SupBotHom` `BoundedLattice:509`, `BoundedLatticeHom` `:539`,
  `sSupHom` `CompleteLattice:553`, `CompleteLatticeHom` `:584`), each carrying an
  identical `dual_id`/`dual_comp`/`symm_dual_id`/`symm_dual_comp` quartet — about 36
  boilerplate lemmas; and exactly one `OrderIso`, `OrderHom.dualIso` (`:525`).
- `orderEmbeddingOfInjective` exists only on the inf side (`Hom/Lattice.lean:139`),
  with no `to_dual` and no sup version, though an injective `SupHom` is equally an
  embedding.
- `subtypeVal` exists for `SupHom`/`LatticeHom`/`SupBotHom`/`BoundedLatticeHom` but
  not for `TopHom`/`BotHom`/`BoundedOrderHom`/`sSupHom`/`sInfHom`/`FrameHom`/`CompleteLatticeHom`.
- `sSupHom` gets only `Bot`/`OrderBot` instances (`Hom/CompleteLattice.lean:311-327`)
  while `SupHom` gets Max/SemilatticeSup/Bot/Top/OrderBot/OrderTop/BoundedOrder
  (`Hom/Lattice.lean:278-310`).
- `≤`↔`<` glue is lossy: `OrderEmbedding.ltEmbedding` needs only `Preorder`
  (`Hom/Basic.lean:619`), but the reverse `orderEmbeddingOfLTEmbedding` needs
  `PartialOrder` on both sides (`:558`); same for `OrderIso.toRelIsoLT` (`:1066`) vs
  `ofRelIsoLT` (`:1084`), whose round-trips (`:1100, 1106`) are `ext; simp`, not `rfl`.
- `swap` exists on `RelHom`/`RelEmbedding`/`RelIso` (`RelIso/Basic.lean:158, 299, 710`)
  but `compl` only on `RelIso` (`:715`).
- `Coe` vs `CoeOut` is picked inconsistently: RelEmbedding→RelHom is `Coe` (`:218`),
  RelIso→RelEmbedding is `CoeOut` (`:577`), InitialSeg→RelEmbedding `Coe`
  (`InitialSeg.lean:71`), PrincipalSeg→RelEmbedding `CoeOut` (`:260`), and
  `PrincipalSeg` additionally declares a raw `CoeFun` (`:263`) where everything else
  uses `FunLike`.
- `Subrel.relEmbedding` (`RelIso/Set.lean:73`) duplicates `Subtype.relEmbedding`
  (`RelIso/Basic.lean:391`); `Set.lean:63` carries a comment admitting the name is a
  compromise because dot-notation "interacts poorly with simpNF".

`InitialSeg` / `PrincipalSeg` both extend `↪r` directly (`InitialSeg.lean:59, 244`);
neither extends the other, and P→I is instance-gated on `[IsTrans β s]` (`:309`).
The consequences are all one-directional: `RelIso → InitialSeg` is free (`:129`),
`InitialSeg → PrincipalSeg` is noncomputable via `Classical.choose_spec` (`:324`),
`InitialSeg.total` is noncomputable with `Classical.choice` (`:550`). Composition is
named four different ways — `transInitial`, `PrincipalSeg.trans`, `relIsoTrans`,
`transRelIso` (`:343, 357, 370, 383`) — plus `InitialSeg.transPrincipal` (`:486`),
which is noncomputable and needs `[IsWellOrder β s]`: I∘P is dramatically harder than
P∘I purely because of how the structures are laid out. `PrincipalSeg.trans` requires
`[IsTrans γ t]` while being *defined as* `transInitial f g`, which needs nothing — the
hypothesis exists only to make a coercion typecheck. And `InitialSeg.antisymm`
(`:177`) arbitrarily keeps `f` and discards `g` (`antisymm_toFun`, `:182`).

Iso direction is chosen ad hoc: `OrderIso.compl : α ≃o αᵒᵈ` (`Hom/Set.lean:233`),
`OrderHom.dualIso : (α →o β) ≃o (αᵒᵈ →o βᵒᵈ)ᵒᵈ` (`Hom/Basic.lean:525`),
`Prod.Lex.prodUnique : α ×ₗ β ≃o α` big→small (`Hom/Lex.lean:154`),
`OrderEmbedding.orderIso : α ≃o Set.range f` small→big (`Hom/Set.lean:111`).

### Where `αᵒᵈ` itself breaks

- A documented, unfixed diamond: `Order/Circular.lean:57-65` — `LE α → Btw αᵒᵈ` is
  inferrable two ways, "the fields are propeq, but not defeq. It is temporarily fixed
  by turning the circularizing instances into definitions."
- Hand transport is ergonomically bad: `Order/Bounded.lean` is full of
  `@bounded_le_inter_le αᵒᵈ s _ a` (`:355, 359, 366, 374, 378, 382, 386`) — explicit
  `@` with underscore placeholders, because named-argument instantiation does not
  elaborate cleanly through the synonym.
- Automation layers collide: `Order/Hom/WithTopBot.lean:78, 139, 156` each carry the
  comment "`simps` could generate this theorem, but `to_dual` is not happy with that
  version."

### Two things that look like plain bugs

- `Order/Hom/Lex.lean:52-54`: `sumLexComplLeft_symm_apply` is character-for-character
  identical to `sumLexComplLeft_apply` (`:48-50`) and never mentions `.symm`. Same at
  `:72-74` vs `:68-70`. Both are `@[simp]`.
- `Order/Hom/CompleteLattice.lean:451`: `OrderIso.toCompleteLatticeHom` is declared
  inside `namespace CompleteLatticeHom` (opened at `:438`), so its actual name is
  `CompleteLatticeHom.OrderIso.toCompleteLatticeHom`.

**[speculation]** `OrderIso.Iic`/`Ici`/`Icc` (`Hom/Set.lean:197, 207, 217`) ask for
`[Lattice α] [Lattice β]` but the proofs look like they only need `map_le_map_iff`;
not tested by weakening.

---

## 8. Products and lex

`Prod.Lex.instLE` is `Prod.Lex (· < ·) (· ≤ ·)`, needing `[LT α] [LE β]`
(`Mathlib/Data/Prod/Lex.lean:54`), while `instLT` is `(· < ·) (· < ·)` (`:56`): `≤`
is not derived from `<`, and the two factors carry different relations. The knock-on
is asymmetric hypotheses — `orderBot` needs `[PartialOrder α] [Preorder β]` (`:206`),
and the `DenselyOrdered` variants hypothesise only on `β` (`:224, 239`).

Separately, on the *pointwise* product, `<` is not the product of `<`: it is derived
from `≤` via the `Preorder` default, which forces the disjunctive
`Prod.lt_iff : x < y ↔ x.1 < y.1 ∧ x.2 ≤ y.2 ∨ x.1 ≤ y.1 ∧ x.2 < y.2`
(`Order/Basic.lean:934-946`). A structure that treated `<` as primitive would not
produce that shape.

---

## 9. Complete lattices

Beyond the field redundancy in §3:

- `CompleteSemilatticeSup` / `CompleteSemilatticeInf`
  (`CompleteLattice/Defs.lean:60, 70`) are two hand-written structures;
  `@[to_dual]` on the second only registers the pairing.
- `CompleteLinearOrder` (`:245`) extends `CompleteLattice, BiheytingAlgebra, Ord` —
  notably *not* `LinearOrder`, with an inline comment "we do not use
  `extends LinearOrder α`, and instead construct the forgetful instance manually"
  (`:243-244`, instance at `:259`). No reason is given. As a consequence it
  re-declares `le_total`, `toDecidableLE`, `toDecidableEq`, `toDecidableLT`,
  `compare` and `compare_eq_compareOfLessAndEq` verbatim from `LinearOrder`
  (`:246-258`) — the redundant-data problem of §3, duplicated a second time.
- The purest junk-value-as-load-bearing declaration in the library,
  `Order/SetNotation.lean:63-65`:
  `instance (priority := 50) infSet_to_nonempty (α) [InfSet α] : Nonempty α := ⟨sInf ∅⟩`
  — inhabitedness of the type derived entirely from a junk value.
- `SetNotation.lean:79-105` vs `:107-131`: the `⨆` and `⨅` delaborators are ~26 lines
  of metacode each, duplicated character for character. Meta code cannot be dualised.
- `CompleteLattice/Basic.lean:515-544`: `biSup_lt_eq_iSup` / `le` / `gt` / `ge` are
  tagged `@[to_dual (dont_translate := ι)]` — they are duals *in the index type*, and
  the tag explicitly refuses that dualisation. Four hand-written where two plus
  index-duality would do.
- `CompleteLattice/Defs.lean:345-359`: `Equiv.supSet` / `Equiv.infSet`, hand-duplicated.
- `CompleteSublattice.lean` has zero `to_dual`: `top_mem`/`bot_mem` (`:69, 71`),
  `instSupSet`/`instInfSet` (`:79, 82`), `coe_sSup`/`coe_sInf` all typed twice — and
  it defines a `Top` instance (`:181`) with no `Bot` instance at all.
- `CompletePartialOrder.lean` is one-sided by construction (no `InfSet`), and the
  scar shows in a class *name*: `ConditionallyCompletePartialOrderSup` (`:101`).
  `:81` carries `--TODO: We could mimic more sSup/iSup lemmas`.
- `CompleteLattice/Basic.lean:91`: `-- TODO(Jeremy): get this automatically`.

### Frames and coframes

`CompleteBooleanAlgebra.lean` is 966 lines with **4** `to_dual` uses, against 154 in
`CompleteLattice/Basic.lean` — a stalled conversion. The class pairing is only
achieved with the linter muzzled (`:85`,
`set_option linter.translate.warnInvalid false in` immediately before `@[to_dual]`).
The `section Coframe` lemmas (`:495-567`) are about ten hand-typed
`@X αᵒᵈ _ _ _` one-liners, of which only two (`iInf_sup_iInf:524`,
`iInf_sup_of_monotone:536`) carry `@[to_dual existing]`, so the translator does not
know the rest are pairs. `Frame.MinimalAxioms` (`:143-181`) and
`Coframe.MinimalAxioms` (`:183-221`) are ~40 lines mirrored by hand with no
transport; likewise `Function.Injective.frame`/`.coframe` (`:777`/`:789`) and
`Equiv.frame`/`.coframe` (`:908`/`:914`).

Genuinely missing duals there: the `symmDiff` block (`:662-699`, 7 lemmas — no
`*_symmDiff_iInf*` exists anywhere in Mathlib) and the disjointness block
(`:440-458`, 6 lemmas — no `Codisjoint` counterparts), even though
`CompleteLattice/Lemmas.lean:154, 159` *does* dualise `disjoint_sSup_left/right`.
Same concept, dualised in one file, not the other.

Arbitrary axiom choice, again: `CompletelyDistribLattice` (`:131`) and
`CompleteAtomicBooleanAlgebra` (`:711`) take `iInf_iSup_eq` as the field and derive
`iSup_iInf_eq` (`:333`) — while the docstring at `:703` claims "We take
`iSup_iInf_eq` as the definition here", naming the *other* one. Doc and code disagree.
And `:615`, `:710`: `-- We do not directly extend CompleteDistribLattice to avoid
having the hnot field` — deliberate one-sidedness, keep `compl`, drop `hnot`.

---

## 10. Galois connections and closure operators

Good news first: the `co-` side of Galois connections is now a *generated* dual, not
a maintained copy. `GaloisConnection/Defs.lean:40` tags the definition
`@[to_dual self (reorder := α β, 3 4, l u)]`, and essentially every lemma in
`Defs.lean` and `Basic.lean` is dualised, so the whole `GaloisCoinsertion` API is
generated.

The exceptions are exactly what the tool's limits predict:

- The two **structures** `GaloisInsertion` (`Defs.lean:205`) and `GaloisCoinsertion`
  (`:219`) are hand-written twins.
- `GaloisConnection.id` (`:161`), `.compose` (`:164`), `.dfun` (`:168`), and the
  `l_comm_of_u_comm` (`:176`) / `u_comm_of_l_comm` (`:184`) pair: hand-paired.
- `GaloisInsertion.liftLattice` (`Basic.lean:361`) and
  `GaloisCoinsertion.liftLattice` (`:367`): two abbrevs stitched with
  `@[to_dual existing]`.
- `gc_sSup_Iic` (`:412`) / `gc_Ici_sInf` (`:417`): hand-written, no `to_dual`, and the
  inf version has to be stated with explicit `toDual ∘ Ici` / `sInf ∘ ofDual`
  wrapping because `Set α` is not self-dual. Same for `gi_sSup_Iic` (`:422`) /
  `gci_Ici_sInf` (`:427`).

Because `to_dual` does not carry docstrings (`Tactic/Translate/ToDual.lean:64`),
generated declarations inherit wrong prose: `GaloisConnection/Defs.lean:241-242`
gives `toGaloisCoinsertion` the docstring "Make a `GaloisCoinsertion` between `αᵒᵈ`
and `βᵒᵈ` from a `GaloisInsertion` between `α` and `β`", which describes
`GaloisCoinsertion.dual` (`:299-300`) — and that declaration carries the identical
string. `:433-435` similarly says "`untop' ⊥`" for a top-side lemma.

**Data that is provably redundant, kept for defeq**: `GaloisInsertion.choice`
(`Defs.lean:207`) is a field with an accompanying proof `choice_eq : ∀ a h, choice a h = l a`
(`:213`). The Implementation details section (`Basic.lean:30-42`) explains the payoff:
without it, `inf` on subgroups would come out as `Subgroup.closure (↑S ∩ ↑T)` rather
than plain intersection. You can see it in `liftCompleteLattice` (`Basic.lean:388-398`):
`sSup := fun s => l (sSup (u '' s))` is direct, while `sInf` routes through
`gi.choice`. Deliberately asymmetric.

### The closure operator has no dual at all

`Order/Closure.lean` is 546 lines with **zero** `to_dual`, and there is no
`CoclosureOperator`, interior operator, kernel operator, or `UpperAdjoint` anywhere
in Mathlib. The one-sidedness is visible inside the file:

- `closure_inf_le` (`:232`) alone, against four sup lemmas — `closure_sup_closure_le`
  (`:240`), `_left` (`:243`), `_right` (`:248`), `closure_sup_closure` (`:251`)
- `closure_top` (`:225`) + `isClosed_top` (`:228`), no bot versions
- `sInf_isClosed` (`:268`), no `sSup` version; `ofCompletePred` (`:262`) takes
  closure-under-`sInf` only
- `closure_iSup_closure` (`:274`), `closure_iSup₂_closure` (`:279`), no `iInf` versions
- only `LowerAdjoint` (`:309`), no `UpperAdjoint`

This one is mathematically coherent — closures *are* inf-of-closed and sup-preserving
— but the result is that the dual half of the theory is simply absent rather than
transported. A symmetric design would have it for free.

`ClosureOperator.IsClosed` (`:69`) is another derived-but-made-data field, with the
comment "By default, this is defined as `c.IsClosed x := (c x = x)`… We allow an
override to fix definitional equalities" — the same move as `GaloisInsertion.choice`.

### Fixed points

`Order/FixedPoints.lean` uses no `to_dual`; it dualises by hand with `f.dual`, and
does so inconsistently. `lfp` is primitive, `gfp` derived — mostly:

- `le_gfp` (`:98`) and `gfp_le` (`:101`) are written out directly from
  `le_sSup`/`sSup_le`, even though every other `gfp` lemma in the same block
  (`isFixedPt_gfp:104`, `map_gfp:108`, `map_le_gfp:111`, `gfp_le_map:114`,
  `isGreatest_gfp_le:117`, `isGreatest_gfp:120`, `gfp_induction:123`) is `f.dual.xxx`.
- `lfp_le_fixed` (`:61`) has no `le_gfp_fixed` counterpart.
- `nextFixed` (`:181`) is `{ f.dual.prevFixed x hx with val := (const α x ⊔ f).lfp }` —
  reuses the dual's *proof* but overrides the *value* to fix defeq.
- The `SemilatticeSup` instance (`:241`) is fully hand-written; `SemilatticeInf`
  (`:247`) uses `OrderDual.instSemilatticeInf (fixedPoints f.dual)` but still supplies
  `inf` explicitly for defeq.
- The Knaster–Tarski `CompleteLattice` instance (`:253-266`) writes both the `sSup`
  and `sInf` sides out longhand.
- `gfp_eq_sInf_iterate` (`:282`) needs `ωScottContinuous f.dual` because there is no
  `ωScottCocontinuous` — the missing dual leaks into the statement of the lemma.
- `:213`: `-- Porting note: x ⊓ y without the .vals fails to synthesize Inf instance`.

---

## 11. Conditionally complete lattices: undetermined by design

The junk-value convention is pinned in three stages, each pinning only part of it:

1. `ConditionallyCompleteLattice/Defs.lean:46-50` — two fields,
   `isLUB_csSup`/`isGLB_csInf`, both gated on `Nonempty ∧ Bdd`. Empty and unbounded
   sets are entirely free.
2. `Defs.lean:75-78` — `ConditionallyCompleteLinearOrder` adds
   `csSup_of_not_bddAbove : ¬BddAbove s → sSup s = sSup ∅`, tying unbounded *to*
   empty. One free parameter now, not two.
3. `Defs.lean:94-95` — `ConditionallyCompleteLinearOrderBot.csSup_empty : sSup ∅ = ⊥`.
   Pinned at last — **on the sup side only**.

There is no `ConditionallyCompleteLinearOrderTop` in Mathlib, and no general
`csInf_empty`. So even in `...LinearOrderBot`, `sInf ∅` remains undetermined.
`csInf_univ` exists (`Basic.lean:556`) with no `csSup_univ`.

The library states the situation itself, `Basic.lean:902-905`: "`sSup` and `sInf`
both return junk values for sets which are empty or unbounded. The extension of
`sSup` to `WithTop α` fixes the unboundedness problem and the extension to
`WithBot α` fixes the problem with the empty set." And `Basic.lean:280-284`, on
`lt_csSup_of_lt`, is the clearest statement of why this world cannot mirror the
complete one: "This is essentially an iff, except that the assumptions for the two
implications are slightly different (one needs boundedness above for one direction,
nonemptiness and linear order for the other one), so we formulate separately the two
implications, contrary to the `CompleteLattice` case."

**The junk value leaks into statements.** A whole family carries `sSup ∅` as a
correction term in the hypothesis or the conclusion:

- `Indexed.lean:282` `ciSup_subtype` needs `(hf' : sSup ∅ ≤ iSup f)`; likewise
  `ciSup_subtype_fun` (`:324`), `csSup_image` (`:338`), `cbiSup_id` (`:348`),
  `ciSup_image` (`:358`)
- `Indexed.lean:452`
  `cbiSup_eq_of_not_forall : ⨆ (i) (h : p i), f ⟨i,h⟩ = iSup f ⊔ sSup ∅` — the junk
  value in the conclusion
- `ConditionallyCompleteLattice/Finset.lean:73, 91, 101, 111, 123, 165-187` —
  hypothesised on `∃ x ∈ s, sSup ∅ ≤ f x`, because `s.Nonempty` is not enough

`Indexed.lean:383-384` spells out the consequence for `ciSup_exists_le`: "Note that
equality need not hold: consider `ι := Bool, p := (·), α := ℤ, f := fun _ ↦ -1`, then
the LHS is `-1` but the RHS is `-1 ⊔ sSup ∅ = -1 ⊔ 0 = 0`."

And the payoff is one-sided: `Finset.lean:293-326` re-states the same six lemmas
under `...LinearOrderBot` with the junk hypothesis downgraded to plain `s.Nonempty`
— **all six on the sup side**, because `⊥` cooperates there and there is no dual
class. That is the textbook case of a theorem stated one way because the junk value
happened to cooperate.

**The prime convention means different things on the two sides**
(`Basic.lean:553-626`): on the sup side `'` marks a dropped `Set.Nonempty`
(`csSup_le_iff':572`, `csSup_union':613`, `csSup_insert':623`, `isLUB_csSup':565`);
on the inf side it marks a dropped `BddBelow` (`csInf_le':591`,
`csInf_le_csInf':601`). And `le_csInf_iff''` (`:587`) carries a *double* prime purely
because `le_csInf_iff'` was already taken at `:521` by an unrelated `WellFoundedLT`
lemma.

`ℤ` shows the arbitrariness cashed out: `Data/Int/ConditionallyCompleteOrder.lean:29-45`
picks **0** for both junk values by fiat. Nothing forced it — `ℤ` is a
`ConditionallyCompleteLinearOrder`, not a `...Bot`.

`InfSet` is arguably derivable data here too: `conditionallyCompleteLatticeOfsSup`
(`Defs.lean:141`) derives `sInf s := sSup (lowerBounds s)`, and
`csSup_lowerBounds_eq_csInf` (`Basic.lean:242`) proves they agree on nonempty bounded
sets. So the entire remaining content of the `InfSet` field is *which junk values you
want on the inf side*.

---

## 12. Bounds — the well-behaved corner, and its scars

`Bounds/Defs.lean` is the cleanest part of the folder: all six notions are
`to_dual`-generated, and `IsLUB s := IsLeast (upperBounds s)` — so the "four notions"
are really two.

Even here:

- `Bounds/Basic.lean:861-879` — `IsLUB.exists_between` and `'` are marked
  `@[to_dual none]` (dual explicitly *suppressed*), then `IsGLB.exists_between` and
  `'` are written out below with independent proofs. Four declarations where two
  would do.
- `Bounds/Basic.lean:359, 367, 373, 379` — **`bbdAbove_range_sup`** and friends: a
  typo ("bbd") baked into four public names and used downstream at
  `Indexed.lean:176, 411, 414`.
- `Bounds/Basic.lean:818` — `-- TODO: to_dual doesn't work with AntisymmRel`.
- `Bounds/OrderIso.lean` (61 lines) uses no duality mechanism at all; every GLB lemma
  is hand-written via `f.dual`.
- `Bounds/Image.lean:105` `Monotone.mem_upperBounds_image` is an implication, while
  `:161` `StrictMono.mem_upperBounds_image` is an iff in the *other* direction —
  near-identical names, opposite shapes.

The `Monotone`/`Antitone` limitation of `to_dual` (§0, limitation 2) shows up as bare
comments in the source: `CompleteLattice/Lemmas.lean:73`
(`-- to_dual cannot translate between Monotone and Antitone`), so
`Monotone.iSup_nat_add` (`:74`) and `Antitone.iInf_nat_add` (`:77`) are two hand
proofs; same failure at `CompleteLattice/Basic.lean:546-556`.

---

## 13. Well-foundedness: how many notions, and which are hats

**Same thing, different hat:**

- `WellFounded` is a one-constructor wrapper on `∀ a, Acc r a` (core `Init/WF.lean:60`).
- `IsWellFounded α r` is a one-field Prop class on `WellFounded` (`RelClasses.lean:163`).
- `WellFoundedLT` is an `abbrev` for `IsWellFounded α (· < ·)` (`RelClasses.lean:254`),
  and `WellFoundedGT` is not written at all — it is `to_dual`-generated on the same line.
- `WellQuasiOrdered` ↔ `WellQuasiOrderedLE`: one field (`WellQuasiOrder.lean:42, 127`).
- `Set.IsWF` / `Set.IsPWO` are defeq unfoldings of their `...On` forms.

**Genuinely different strengths:** `Acc` < `WellFounded`; `IsWellFounded` <
`IsWellOrder` (adds trichotomy, `RelClasses.lean:271`); `IsWF` < `IsPWO`
(`IsPWO.isWF` one-way, `WellFoundedSet.lean:445`; equivalent only on linear orders,
`:575`); `WellQuasiOrderedLE → WellFoundedLT` one-way (`WellQuasiOrder.lean:145`, iff
only on `LinearOrder`, `:204`).

**The odd one out is `WellFoundedRelation`** (core `Init/WF.lean:73`): `Type`-valued,
carrying the relation as *data*, which is why termination checking uses it. There are
three separate routes into it — `IsWellFounded.toWellFoundedRelation`
(`RelClasses.lean:232`), `WellFoundedLT.toWellFoundedRelation` (`:317`),
`IsWellOrder.toHasWellFounded` (`:330`) — and the last one's name is a dead Lean 3
name that does not match the other two.

**The sharpest ad-hoc find here**: the artinian/noetherian pair is defined by two
*different mechanisms*. `IsArtinian R M` is an `abbrev` for
`WellFoundedLT (Submodule R M)` (`RingTheory/Artinian/Defs.lean:43`) — definitionally.
`IsNoetherian` is a class with a different definition, `∀ s, s.FG`
(`RingTheory/Noetherian/Defs.lean:62`), only propositionally tied to `WellFoundedGT`
via `isNoetherian_iff'` (`:115`), which itself routes through a four-way TFAE in
`Order/CompactlyGenerated/Basic.lean:270`. Two halves of one classical duality, with
different definitional behaviour. `Noetherian/Defs.lean:60` carries
`-- TODO: should this be renamed to Noetherian?`.

**Where `<` vs `>` forces literal duplication:**

- `BddBelow.wellFoundedOn_lt` (`WellFoundedSet.lean:730`) vs
  `BddAbove.wellFoundedOn_gt` (`:738`) — copy-paste.
- `WellFounded.not_rightTotal` / `not_leftTotal` (`WellFounded.lean:98, 105`) —
  near-identical bodies.
- `WellFounded.min` (`:118`) and `WellFounded.sup` (`:192`) have **no `max`/`inf`
  counterparts at all**, and `WellFounded.min_le` (`:207`) is explicitly
  `@[to_dual none]`, preceded by
  `-- TODO: the name WellFounded.min is incorrect when the assumption is that > is well-founded`.
- `Set.IsWF.min` has a whole family (`min_mem`, `not_lt_min`, `min_le`, `le_min_iff`,
  `min_union`, `WellFoundedSet.lean:660+`) and there is **no `IsWF.max`**.

**Missing halves:**

- No `WellQuasiOrderedGE` anywhere. The class docstring (`WellQuasiOrder.lean:125`)
  documents the resulting convention clash itself: "Note that this is unlike
  `WellFoundedLT`, which instead takes a `<` relation." WQO is stated on `≤`,
  well-foundedness on `<`.
- `OrderIsoNat.lean` gives the monotone chain condition only on the GT side:
  `wellFoundedGT_iff_monotone_chain_condition'` (`:196`), `..._condition` (`:213`),
  `monotonicSequenceLimitIndex`/`Limit` (`:237, 242`). The LT side gets one
  convenience lemma, `WellFoundedLT.antitone_chain_condition` (`:229`), whose own
  docstring says "It is provided for convenience" — no iff.
- `BourbakiWitt.lean` proves only the inflationary direction
  (`nonempty_fixedPoints_of_inflationary`, `:219`); no deflationary dual.

**Zorn** (`Order/Zorn.lean`, 11 statements). The naming scheme is documented at
`:24-28`. The `⊆`/`⊇` pair is *cheap*, not duplication — `zorn_subset` is literally
`zorn_le₀ S h` (`:145`), `zorn_superset` goes via `(Set α)ᵒᵈ` (`:154`). The real gap
is that there is **no `zorn_ge` / `zorn_ge_nonempty` / `zorn_ge₀`** at all: the dual
exists only at the sets-of-sets level, never at general preorder level. And
`zorn_le_nonempty_Ici₀` (`:133`) has no `Iic₀`.

Three encodings of "chain" coexist: the predicate `IsChain`, the bundled `Flag`
(`Zorn.lean:180`), and a fresh `structure NonemptyChain` with its own `SetLike`
instance in `BourbakiWitt.lean:36` that reuses neither.

**Known-unfinished renames**: `WellFoundedSet.lean:44` *and again at* `:251` carry a
TODO to rename `PartiallyWellOrderedOn` → `WellQuasiOrderedOn` and `IsPWO` → `IsWQO`.
So PWO/WQO is currently two names for one concept, and
`IsAntichain.finite_of_partiallyWellOrderedOn` (`:306`) sits next to a TODO to prove
it via `IsAntichain.finite_of_wellQuasiOrdered` — the two proofs (`:306` and
`WellQuasiOrder.lean:48`) being near-duplicates right now.

Two instances were deliberately demoted, for reasons unrelated to mathematics:
`Subsingleton.isWellOrder` is not an instance because
`-- This isn't made into an instance as it loops with Std.Irrefl r`
(`RelClasses.lean:334`), and `Finite.to_wellQuasiOrderedLE` was demoted because it was
"implicated in slow typeclass resolutions" (`WellQuasiOrder.lean:140`).

---

## 14. min / max tie-breaking

`min a b = if a ≤ b then a else b` returns the **left** argument on a tie;
`max a b = if a ≤ b then b else a` returns the **right**
(`Order/Defs/LinearOrder.lean:70-75`). Antisymmetry makes a tie mean `a = b`, so it
never matters up to `=`. It matters *definitionally*, and it leaks:

- `min_def'` / `max_def'` — the `if b ≤ a then …` forms
  (`Defs/LinearOrder.lean:147, 151`) — are **not `rfl`**; they need `lt_trichotomy`
  plus `simp`. So `le_total` is what makes the two tie-breaking conventions agree, and
  the mirrored form is a theorem, not a definition.
- `Order/OrderDual.lean:88-91`: the `LinearOrder αᵒᵈ` instance must set
  `min_def := max_def'` and `max_def := min_def'` — the primed forms, precisely
  because the unprimed ones do not line up.
- `Order/OrderDual.lean:59-61`: `Max αᵒᵈ := ⟨fun a b ↦ h.min a b⟩`, arguments **not**
  swapped. So dual-`max` returns left-on-tie while native `max` returns
  right-on-tie: the same element, a different term.
- `Order/Std.lean:272-279`: bridging core's `LawfulOrderLeftLeaningMin`/`Max`,
  `min_def` is one word (`Std.min_eq_if`) but `max_def` needs a five-line
  `split`/`if_pos` proof appealing to `le_antisymm` — because core's left-leaning max
  is `if b ≤ a then a else b` and mathlib's is `if a ≤ b then b else a`. One concept,
  two conventions, one of which costs a proof.
- `min_ind` (`Defs/LinearOrder.lean:135`) is hand-written and `max_ind` (`:141`) is
  `@[to_dual existing]` — both spelled out, because their argument orders differ.
- `maxDefault` / `minDefault` exist standalone (`:37-42`) and the class does not use
  them; it inlines the same `if`.

`MinMax.lean` is only 174 lines and nearly all `to_dual`. What is left:
`Max.left_comm` / `Max.right_comm` deprecated aliases (`:136-137`) with **no `Min.*`
counterparts anywhere in Mathlib**; and a naming convention that is not dual-stable —
`le_max_of_le_left` → `min_le_of_left_le` (`:63`), `le_of_max_le_left` →
`le_of_le_min_left` (`:160`), both needing explicit dual names because the
auto-generated name would be wrong.

---

## 15. The min/max/minimal/atom/succ scoreboard

| pair | mechanism | primary side |
|---|---|---|
| `IsMin`/`IsMax`, `IsBot`/`IsTop` | `to_dual`, fully | min/bot — in a file called `Max.lean` |
| `NoMinOrder`/`NoMaxOrder`, `NoBot`/`NoTop` | `to_dual`, fully | min/bot |
| `Minimal`/`Maximal` | `to_dual` for the order part, **hand-written parallel for the `Set` part** | minimal |
| `min`/`max` | `to_dual` for lemmas; both are `LinearOrder` *fields* | min |
| atom/coatom, `IsAtomic`/`IsAtomistic`/`IsStronglyAtomic` | **fully hand-written parallel, zero `to_dual`** | **atom, heavily** |
| `SuccOrder`/`PredOrder` | two hand-written classes, cross-registered; lemmas ~97% `to_dual` | succ |
| `IsSuccLimit`/`IsPredLimit` | two hand-written structures, cross-registered; lemmas ~all `to_dual` | succ |

Structures and classes are the recurring exception, for the reason in §0.

### `Minimal.lean` has a split personality

`Minimal`/`MinimalFor` (`Defs/Unbundled.lean:286, 303`) are both `to_dual`'d, and
`Order/Minimal.lean:55-290` is ~100% generated. Then `:295-385`, the `Set`/`⊆`
section, is hand-written parallel — and it has drifted in *shape*, not just spelling:
`Set.minimal_iff_forall_sdiff_singleton` (`:347`) removes a point while
`Set.maximal_iff_forall_insert` (`:372`) inserts one. They are not literal duals.
Mathlib flags it at `:382` with a TODO to generalise both, and the header TODO
(`:35-36`) says they should both become covering / `IsStronglyAtomic` statements.
`Unbundled.lean:292` carries `@[to_dual le_of_ge] -- TODO: improve this naming`.

### `Atoms.lean` is the big untouched one

**Zero `to_dual` in 1315 lines** — and none in `Atoms/Finite.lean` either. `IsAtom`
(`:74`) and `IsCoatom` (`:158`) are two hand-written defs that *are* defeq under the
dual: `isCoatom_dual_iff_isAtom` (`:162`) and `isAtom_dual_iff_isCoatom` (`:167`) are
both `Iff.rfl`, and the module docstring at `:48` calls it "(definitional) duality".
Same for `IsAtomic`/`IsCoatomic` (`:333, 339`), `IsAtomistic`/`IsCoatomistic`
(`:565, 571`), `IsStronglyAtomic`/`IsStronglyCoatomic` (`:417, 428`).

So the statements are mirrored by hand while the proofs are often borrowed through
`αᵒᵈ` anyway — `IsCoatom.of_isCoatom_coe_Ici` (`:180`) is literally
`@IsAtom.of_isAtom_coe_Iic αᵒᵈ …`; `IsCoatom.iInf_le` (`:262`) is
`IsAtom.le_iSup (α := αᵒᵈ)`.

The atom side is far better developed:

- The `IsAtomistic` results block (`:605-625`) has `isLUB_atoms_le`,
  `isLUB_atoms_top`, `le_iff_atom_le_imp`, `eq_iff_atom_le_iff`. The matching
  `namespace IsCoatomistic` (`:627-643`) contains only two instances — no
  `isGLB_coatoms_ge`, no `le_iff_coatom_*`.
- `sSup_atoms_le_eq` (`:648`), `sSup_atoms_eq_top` (`:653`) — no `sInf_coatoms_*`.
- `BooleanAlgebra.le_iff_atom_le_imp` (`:524`), `..eq_iff_atom_le_iff` (`:535`) — no
  coatom versions.
- `isAtom_single` (`:1235`), `isAtom_iff_eq_single` (`:1239`), `isAtom_singleton`
  (`:1290`) against only `isCoatom_singleton_compl` (`:1308`).
- The other direction, once: `IsCoatom.sup_eq_top_of_ne` (`:320`) has no
  `IsAtom.inf_eq_bot_of_ne`.
- Naming drift inside one pair: `isAtomic_of_orderBot_wellFounded_lt` (`:512`) vs
  `isCoatomic_of_orderTop_gt_wellFounded` (`:516`).

### SuccPred

`PredOrder` is its own class (`SuccPred/Basic.lean:62-70`), tagged
`@[to_dual (attr := ext)]` to register it as `SuccOrder`'s (`:50`) dual, with a
separate `instance [SuccOrder α] : PredOrder αᵒᵈ` at `:72`. The un-migrated remainder
is labelled: `:630-656` is headed
`-- TODO: auto-generate all of these through to_dual`, and `:224` says
`-- to_dual doesn't support Monotone.monotone_iterate_of_le_map, so we can't use to_dual here`.

The `Set.OrdConnected` section (`:850-930`) is hand-written parallel and has drifted:
`coe_pred_of_mem` (`:889`, proved by `simp [h]`) vs `coe_succ_of_mem` (`:913`, proved
by `split_ifs <;> trivial`), and likewise for `isMin_of_pred_notMem` /
`isMax_of_succ_notMem` and `pred_notMem_iff_isMin` / `succ_notMem_iff_isMax`. Also
`gc_pred_succ` (`:675`) is untagged with no `gc_succ_pred`, and `le_le_succ_iff`
(`:356`) vs `pred_le_le_iff` (`:659`) disagree on word order.

`Limit.lean` is symmetric (all four recursors dualised, `:566, 616, 672, 729`) but
ships two copy-paste bugs in hand-supplied dual docstrings: `:209`, the doc for
`IsPredPrelimit.mid`, says "`IsSuccPrelimit.mid`"; `:727`, the doc for
`PredOrder.limitRecOn`, says "minimal" where it should say maximal.

---

## 16. The monotonicity grid

This is where `to_dual`'s second limitation bites hardest. There are **two
independent dual axes** — dualise the domain, dualise the codomain — and one dual
slot. Mathlib picked "dualise both", registering all eight predicates as *self*-dual
(`Monotone/Defs.lean:65, 71, 77, 83, 89, 95, 102, 109`, via
`to_dual_insert_cast Monotone := forall_comm.eq` and `by grind only` for the `On`
variants). So `to_dual` hands you the `≤`/`<` duality for free and gives **nothing**
on the mono/anti axis. Every `Monotone` → `Antitone` pair is still manual.

The axes actually present: mono/anti × `≤`/`<` × global/`On` — the eight core cells,
all populated as defs (`Defs.lean:62-107`), all eight with `Decidable` instances
(`:117-133`), all eight with dual-iff plus aliases (`Basic.lean:77-213`) — plus
domain-vs-codomain duality carried as three separate transports `.dual_left`,
`.dual_right`, `.dual` (`Basic.lean:167-213`, 24 aliases), plus
subsingleton-domain-vs-codomain encoded as a *prime*: `Subsingleton.monotone` vs
`Subsingleton.monotone'` (`Defs.lean:291, 297`).

Below the definitions it thins fast. `Monovary.lean` (~92 declarations),
`MonovaryOrder`, `Odd.lean`, `Union.lean`, `Extension.lean`: zero `to_dual`.

**Mechanical repetition, measured**: `Defs.lean:369-379` — `Monotone.comp`,
`comp_antitone`, `Antitone.comp`, `comp_monotone` are all literally
`fun _ _ h ↦ hg (hf h)`. Then `:384-396` repeats it for `*On`, `:398-408` for Strict,
`:413-427` for Strict + On, `:429-455` for `*On.comp` with `MapsTo`. **Twenty lemmas,
four distinct proof shapes.**

Worst copy-paste: `Monotone/Union.lean` — `StrictMonoOn.union` (~`:30`) and
`MonotoneOn.union_right` (~`:76`) have byte-identical `have A` / `have B` blocks (the
ten-line `rcases eq_or_lt_of_le` dance), differing only in `hxc` vs `hxc.le`. The
anti versions immediately below are one-liners via `.dual_right`. Half the file got
factored and half did not.

`monotone_iff_forall_lt` / `antitone_iff_forall_lt` (`Defs.lean:247-254`) differ by
`.le` vs `.ge` in one position, and all four (with the `On` pair at `:257-266`) are
tagged `@[to_dual none]` — explicitly opted out.

**Missing cells** (verified absent repo-wide):

- `strictMonoOn_nat_Ici_of_lt_succ`, `strictMono_add_nat_of_lt_succ`,
  `strictMono_add_nat_iff_strictMonoOn_nat_Ici` do not exist. `Monotone` has all
  three (`Basic.lean:528, 534, 539`), `Antitone` has all three mirrored (`:548-563`),
  Strict has only `strictMono_nat_of_lt_succ` (`:565`) / `strictAnti_nat_of_succ_lt`
  (`:568`).
- `Antitone.prodMk` / `antitone_prodMk_iff` are absent, though `monotone_prod_iff` /
  `antitone_prod_iff` both exist (`Defs.lean:523, 529`) and `Monotone.prodMap` /
  `Antitone.prodMap` both exist (`:517, 520`). Within four adjacent product lemmas,
  one axis is complete twice and incomplete once.
- `MonotoneOn.eq_of_ge_of_le` is absent; the non-`On` pair is at `Basic.lean:442, 449`.
- `StrictAnti.add_le_nat` is absent; `StrictMono.add_le_nat` is at `Basic.lean:263`.
- `monotone_lam`/`monotone_app`/`antitone_lam`/`antitone_app` (`Defs.lean:152-162`):
  2×2 on mono/anti, **zero** Strict versions.
- `.imp` (the strict-implicit stripper) exists in all four non-`On` cells
  (`Defs.lean:186-200`) and **none** of the four `On` cells.

**Admitted awkwardness, one item of it substantive**:

- `Basic.lean:64-70`: "Strictly, many of the `*On.dual` lemmas in this section should
  use `ofDual ⁻¹' s` instead of `s`, but right now this is not possible as
  `Set.preimage` is not defined yet, and importing it creates an import cycle."
  Twelve lemmas knowingly state the wrong thing because of import ordering.
- `Basic.lean:43-46`: the whole ℕ/ℤ block is admitted to be a specialisation that
  wants `SuccOrder` + `IsSuccArchimedean`; plus `:669`,
  `-- TODO@Yael: Generalize the following four to succ orders`.
- `Basic.lean:533, 538, 555, 560`: `-- TODO replace { x | k ≤ x } with Set.Ici k`,
  repeated four times — once per copy-pasted lemma. The pattern in miniature.
- `Defs.lean:35-38`, duplicated verbatim at `Basic.lean:38-41`: "Some of these
  definitions used to only require `LE α` or `LT α`. The advantage of this is unclear
  and it led to slight elaboration issues."

**Naming inconsistencies, all within a few lines of each other:**

- `MonotoneOn.strictMonoOn_iff_injOn` (`Basic.lean:435`) vs
  `AntitoneOn.strictAnti_iff_injOn` (`:438`) — the anti one dropped the `On`.
- `MonotoneOn.comp_AntitoneOn` / `AntitoneOn.comp_MonotoneOn` (`Defs.lean:432, 439`)
  capitalise the suffix, against `Monotone.comp_antitone` (`:372`) and
  `MonotoneOn.comp_antitoneOn` (`:388`) nearby; and
  `MonovaryOn.comp_monotone_on_left` (`Monovary.lean:151`) uses snake_case.
- `Subtype.mono_coe` vs `Subtype.strictMono_coe` (`Defs.lean:494, 497`) — `Monotone`
  abbreviates to `mono`, `StrictMono` does not. Same in `Function.update_mono` /
  `update_strictMono` / `const_mono` / `const_strictMono` (`:560-566`).
- The `le_iff_le` / `le_iff_ge` / `lt_iff_lt` / `lt_iff_gt` convention
  (`Basic.lean:337-381`) renames the relation to match the flipped RHS — but
  `StrictAntiOn.eq_iff_eq` (`:353`) stays `eq_iff_eq` despite its RHS being `b = a`.

`Monovary.lean` is a good control group for what this corner looked like before
`to_dual`: the same four-cell shape, zero tags, and `:167-232` is sixteen consecutive
pure-boilerplate `.dual` / `.dual_left` / `.dual_right` / `_toDual_left` /
`_toDual_right` lemmas.

Finally, a small design choice with wide reach: the `⦃a b⦄` strict-implicit binders
in `Monotone` (`Defs.lean:62`) exist so that `hf h` works and `hf` alone stays a
`Monotone`. The cost is that you cannot use `Monotone f` when the goal is the bare
implication, and mathlib's own note (`Defs.lean:180-184`) half-apologises for the
`.imp` workaround: "However if you find yourself writing `hf.imp h`, then you should
have written `hf h` instead."

---

## 17. Summary: where the asymmetry actually comes from

Four distinct sources, in rough order of how much of the mess each accounts for.

**1. Duality is implemented as name rewriting, not as structure.** Everything in §0
follows from this. Consequences: classes and structures must be duplicated by hand
(the tactic cannot generate them); concepts whose names are not dual cannot be
dualised at all (§4); a concept with *two* dual axes gets one (§16); metacode,
docstrings, and `simps`-generated lemmas fall outside it. `Order/` currently contains
four coexisting duality idioms side by side — the attribute, `.dual` aliases, raw
`@foo αᵒᵈ _ _ h` instantiation, and plain copy-paste — and `Monotone/Basic.lean` uses
all four.

**2. Definitional equality is treated as part of the interface.** This is why
`Preorder` stores `lt`, `LinearOrder` stores `min`/`max`/`compare`/three decidability
instances, `CompleteLattice` stores all six of `sup`/`inf`/`sSup`/`sInf`/`top`/`bot`,
`LocallyFiniteOrder` stores four intervals, `GaloisInsertion` stores a `choice` it
proves equals `l`, and `ClosureOperator` stores an `IsClosed` it proves equals
`c x = x`. In every case the library knows the field is derivable and says so in a
comment; it keeps it so that instances can pick a term that unfolds well. The cost is
that every instance must supply and re-verify redundant data, and every dual instance
must do it again by hand.

**3. Total functions force junk values, and the junk value becomes a convention.**
§11 is the clearest case: `sSup ∅` is left free, then partially pinned, then pinned on
one side only, and the residue shows up as `sSup ∅ ≤ f x` hypotheses in a dozen
lemmas and as `⊔ sSup ∅` in the *conclusion* of at least one. `ℤ` picks 0 for both by
fiat. `Nonempty α` is derived from `⟨sInf ∅⟩`. Junk propagates.

**4. Tooling limitations get written into the mathematics.** `≤` over `≥` because
`rw` cannot unify them; four `≥`-flavoured `Trans` instances because "`calc` gets
confused"; `Subsingleton.isWellOrder` not an instance because it loops;
`Finite.to_wellQuasiOrderedLE` demoted for typeclass-resolution speed; twelve
`*On.dual` lemmas stating the wrong thing because `Set.preimage` is not imported yet.
None of these are mathematical facts, and all of them are visible in the shape of the
library.

**A fifth, smaller one: the library is mid-migration in at least four separate
places at once** — `to_dual` adoption (85 of 312 files in `Order/`), `Std.*` adoption
(most unbundled atomic classes deprecated since 2025-12), `HasCompl` → `Compl`
(deprecated 2026-01-04), `PWO` → `WQO` (TODO, twice, `WellFoundedSet.lean:44, 251`),
and the `Order/README.md` folder reorganisation which is admitted to be "still very
much a vision". Any snapshot therefore shows old and new patterns as equally
canonical, which is exactly the condition under which the old pattern gets copied
forward.

### What a symmetric design would need instead

Not a recommendation, just what the failure modes above point at:

- Duality as a *transport along an involution* that applies to structures, so a class
  and its dual are one object viewed twice — the way `Order/PFilter.lean:45` already
  does it (`structure PFilter P where dual : Ideal Pᵒᵈ`) and `UpperSet`/`LowerSet`
  does not.
- Relation-parametrised definitions rather than `≤`-fixed ones where possible —
  `IsDirected α r` and `Disjoint` show it works and costs nothing.
- One minimal axiom per structure, everything else derived, with defeq control
  obtained some other way than by storing redundant fields.
- Partiality handled by refinement (`WithTop`, dependent argument, subtype) rather
  than by junk values and a ladder of classes that pin them one at a time.

---

## Appendix: things marked speculation

These were not verified against the source and should not be built on.

- **[speculation]** That the `to_dual` rollout is a live, unfinished migration rather
  than something deliberately stopped where it is. The evidence is circumstantial:
  `Tactic/Translate/ToDual.lean` carries a 2025 copyright while `Monotone/Union.lean`,
  `Odd.lean` and `Extension.lean` carry 2022 headers, and there is a dense cluster of
  deprecation dates between 2025-12-22 and 2026-06-11. No git history or PR was read.
- **[speculation]** That `Atoms.lean` has zero `to_dual` because nobody has got to it,
  rather than for a technical reason. The zero is a grep result and solid; the *why*
  is a guess.
- **[speculation]** That the coatom-side gaps in `Atoms.lean` are demand-driven —
  someone needed the atom lemma and never the mirror — rather than deliberate.
- **[speculation]** That `IsTrans` survives the `Std.*` migration specifically because
  of the heterogeneous-`Trans` clash. Nothing in the files says so.
- **[speculation]** That the missing non-strict unbundled → bundled bridge is absent
  because you would need a `<` from somewhere with no canonical choice given only `r`
  (`partialOrderOfSO` gets away with `lt := r`).
- **[speculation]** That `csSup_of_not_bddAbove` exists as a field specifically to
  make `sSup ∅` the single free parameter of the conditional design, and that every
  downstream `sSup ∅ ≤ …` hypothesis is the cost of deferring that choice rather than
  fixing it. No comment states this intent.
- **[speculation]** That `to_dual` could not generate a `FrameHom` dual in any case,
  for want of a bundled coframe-hom target. Not checked.
- **[speculation]** That `OrderIso.Iic`/`Ici`/`Icc` (`Hom/Set.lean:197, 207, 217`)
  could have weaker hypotheses than `[Lattice α] [Lattice β]`; the proofs look like
  they need only `map_le_map_iff`, but this was not tested.
- **[speculation]** That the `Option` leakage catalogued in §6 is confined to
  `WithBot.lean` and `TypeTags.lean`; downstream users (`Algebra/Order/*/WithTop.lean`,
  `Polynomial/Degree/*`) also mention `Option` and were not audited.

### Method note

Counts of `to_dual` usage were taken by grep over the source text. Because `to_dual`
*generates* the dual declaration, a generated declaration does not appear in the
source file — so source-level name-pairing analysis systematically overstates missing
duals in files that use the attribute, and is only reliable for files with zero
`to_dual`. The per-file "converted / untouched" split in §0 is on solid ground; any
raw "N lemmas have no dual" figure is not, and none is quoted here.
