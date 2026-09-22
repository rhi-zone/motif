# mathlib: the analysis tower and the number zoo

Where the ad-hoc structure comes from. Read against the checkout at
`langlands/.lake/packages/mathlib`, commit `520045ab14e26149ee970e2e617ca04b09bde5d6`,
toolchain `leanprover/lean4:v4.32.1`. All paths below are relative to that checkout.

Everything here is from reading the source. Where something is my inference rather than
something the source states, it is marked **[speculation]**.

---

## Part A — the uniform / metric / normed / inner-product tower

### A.1 The one idea that generates most of the mess: forgetful inheritance

There is a single design decision at the root of nearly every redundancy in this tower,
and mathlib states it explicitly. The library note lives in
`Mathlib/Algebra/Group/Defs.lean:441`, `library_note «forgetful inheritance»`.

The problem it solves: if `MetricSpace` merely *implied* `TopologicalSpace` via an
instance, then for a product `α × β` you could reach a topology two ways — take each
metric's topology then the product topology, or take the sup metric then its topology.
Those are equal but **not definitionally** equal, so Lean's kernel sees two different
`TopologicalSpace (α × β)` instances. The note's words: "This approach has created an
instance diamond that does not commute definitionally."

The fix adopted: the rich structure *carries the poor structure as data* plus a proof
field saying the derived one agrees with the carried one. So `UniformSpace` contains a
topology; `PseudoMetricSpace` contains a uniformity *and* a bornology *and* an `edist`;
`SeminormedGroup` contains a whole `PseudoMetricSpace`.

The note is candid that the alternative was considered and rejected on ergonomics:
taking the poor class as an instance parameter "would solve the diamond problem, but it
would lead to a blow up of the number of type classes one would need to declare... and
would create exponential complexity when working with products."

So: **almost every "why is this data instead of derived?" in the tower has the same
answer, and it is a defeq answer, not a mathematical one.** That is the single biggest
finding for a crystal-shaped redesign — in a system where structure equality is
propositional and not defeq-sensitive, most of these fields evaporate.

### A.2 `UniformSpace`

`Mathlib/Topology/UniformSpace/Defs.lean:193`:

```
class UniformSpace (α : Type u) extends TopologicalSpace α where
  uniformity : Filter (α × α)
  symm, comp, nhds_eq_comap_uniformity
```

Two things worth noticing.

**(a) The topology is carried.** Line 183-184 is the comment: "the topological structure
is embedded in the uniform structure to avoid instance diamond issues. See Note
[forgetful inheritance]." The compat field is `nhds_eq_comap_uniformity`.

**(b) The axiom list is asymmetric with its own `Core`.** Right above, at line 129,
`UniformSpace.Core` has four fields: `uniformity`, `refl`, `symm`, `comp`. But the class
`UniformSpace` has no `refl` field — reflexivity is *recovered* from
`nhds_eq_comap_uniformity` (see `UniformSpace.toCore` at line 230, which proves `refl`
from the nhds compatibility). So the same mathematical object has two different
presentations in the same file, with different axiom counts, and `Core` exists precisely
as the escape hatch "for constructions of uniform spaces, when the topology is derived
from the uniform space" (docstring at line 127). `ofCore` / `ofCoreEq` / `toCore` are the
adapters. That's a three-way redundancy (class, Core, adapters) generated entirely by (a).

Nothing in `UniformSpace` is mathematically arbitrary beyond the usual Bourbaki choice of
entourage-filter over, say, a Cauchy-filter or a gauge presentation — the docstring at
line 23-73 is a good statement of that choice and why the filter library made it cheap.

### A.3 The four-way metric split — and it's really more than four

`PseudoEMetricSpace` (`Mathlib/Topology/EMetricSpace/Defs.lean:~145`),
`EMetricSpace` (same file, line 734),
`PseudoMetricSpace` (`Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:141`),
`MetricSpace` (`Mathlib/Topology/MetricSpace/Defs.lean:70`).

Two orthogonal axes:

1. **separated or not** — `eq_of_dist_eq_zero` / `eq_of_edist_eq_zero`. This axis is a
   single Prop field. `MetricSpace extends PseudoMetricSpace` and adds exactly one field;
   `EMetricSpace extends PseudoEMetricSpace` and adds exactly one field. This is cheap
   and honest: the docstrings say it exists because "a lot of elementary properties don't
   require `eq_of_dist_eq_zero`" (`Mathlib/Topology/MetricSpace/Defs.lean:34`).
2. **ℝ-valued vs ℝ≥0∞-valued** — this axis is the expensive one, and it is *not* handled
   by extension in either direction.

On axis 2, the actual shape is surprising. `PseudoMetricSpace` does **not** extend
`PseudoEMetricSpace`. Instead it carries its own `edist` field with a default, plus the
compat proof:

```
edist : α → α → ℝ≥0∞ := fun x y => ENNReal.ofNNReal (.mk (dist x y) …)
edist_dist : ∀ x y, edist x y = ENNReal.ofReal (dist x y) := by …
```

and then a *separate low-priority instance* bridges them,
`PseudoMetricSpace.toPseudoEMetricSpace` at `Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:976`
(and `MetricSpace.toEMetricSpace` at `Mathlib/Topology/MetricSpace/Basic.lean:53`). Same
forgetful-inheritance move, one axis over.

Counting the data fields on `PseudoMetricSpace` (lines 141-153), it carries **four**
redundant-in-principle pieces of data, each with a compat proof and each with a default
value filled by a tactic:

| field | compat proof | what it duplicates |
|---|---|---|
| `edist` | `edist_dist` | `dist` |
| `toUniformSpace` | `uniformity_dist` | `dist` |
| `toBornology` | `cobounded_sets` | `dist` |
| (topology, inside `toUniformSpace`) | `nhds_eq_comap_uniformity` | `dist` |

All four are mathematically determined by `dist`. All four are data. The docstring at
line 136 says why, in so many words: "We make the uniformity/topology part of the data
instead of deriving it from the metric."

**The cost is visible in the API.** Because these fields are data, mathlib needs
`PseudoMetricSpace.replaceUniformity`, `.replaceTopology`, `.replaceBornology` (and metric
versions) purely to fix up defeq when a type already has one of these structures from
elsewhere. Those helpers are used 33 / 28 / 21 times across the library. That is ~82
call sites of pure bookkeeping that exist only because of the diamond workaround. The
docstring is blunt about their purpose: "these are essential to avoid type class
synthesis issues" (`Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:36-39`).

**A real missing dual.** `PseudoEMetricSpace` carries *no* bornology, while
`PseudoMetricSpace` does. Grepping `Bornology` in `Mathlib/Topology/EMetricSpace/Defs.lean`
returns nothing. Mathematically an extended metric does have a natural bornology (bounded
= finite diameter), so this is an asymmetry of convenience, not of mathematics.
**[speculation]** I'd guess this is because the `ℝ≥0∞` bornology is degenerate/less useful
(in an extended metric space, "bounded" and "finite-diameter" can disagree with the usual
intent once `∞` is in play), but I did not find a source comment stating a reason.

**Lemma duplication, measured.** Counting top-level `theorem`/`lemma` declarations across
all of `Mathlib/` by name prefix:

- `dist_*`: 449 declarations, 403 distinct name-stems
- `nndist_*`: 101 declarations, 90 stems
- `edist_*`: 173 declarations, 144 stems
- stems appearing under both `dist_` and `edist_`: **72**
- stems appearing under both `dist_` and `nndist_`: **76**
- stems appearing under all three: **42**
  (e.g. `comm`, `le`, `eq_zero`, `pi_def`, `triangle`-family, `mul_left`, `mul_right`,
  `one_left`, `one_right`, `map`, `single_same`, …)

Same again for diameters: 154 `diam_*` lemmas against 89 `ediam_*` lemmas. And the ball
API forks too — `Metric.ball` for `dist`, `Metric.eball` for `edist`
(`Mathlib/Topology/EMetricSpace/Defs.lean`, `def Metric.eball`).

So the real-vs-extended axis costs on the order of **~100 duplicated statement-shapes**,
and the nonneg-real axis another ~76 on top. This is the clearest case in the tower of
duplication a uniform design would not need: one generalized distance valued in a fixed
ordered structure, with ℝ / ℝ≥0 / ℝ≥0∞ as instances, removes all of it.

### A.4 Norms: three carriers, two derived, one primitive, and a hierarchy of 72

`Mathlib/Analysis/Normed/Group/Defs.lean:60-79` defines three carrier classes:

```
class Norm   (E) where norm   : E → ℝ      -- ‖x‖
class NNNorm (E) where nnnorm : E → ℝ≥0    -- ‖x‖₊
class ENorm  (E) where enorm  : E → ℝ≥0∞   -- ‖x‖ₑ
```

The derivation chain runs *upward*: `NNNorm.toENorm` (line ~88) makes `‖x‖ₑ := (‖x‖₊ : ℝ≥0∞)`,
and `SeminormedGroup.toNNNorm` (`Mathlib/Analysis/Normed/Group/Basic.lean:378`) makes
`‖x‖₊ := ⟨‖x‖, norm_nonneg' x⟩`. So for a seminormed group, `nnnorm` and `enorm` are both
*derived*, not data. Good. And the coherence lemmas are `rfl`
(`coe_nnnorm'`, `enorm_eq_nnnorm`, `toReal_enorm'`), which is the payoff of doing it
by instance rather than by field.

But there's a second, parallel hierarchy where `enorm` **is** primitive:
`ContinuousENorm` → `ESeminormedAddMonoid` → `ENormedAddMonoid` →
`ESeminormedAddCommMonoid` → `ENormedAddCommMonoid`, plus the multiplicative mirror,
all at `Mathlib/Analysis/Normed/Group/Defs.lean:108-181`. The reason is given in the
docstrings and it is a genuinely interesting one: the motivating object is `ℝ≥0∞` itself,
and

> "We don't have `ESeminormedAddCommMonoid` extend `EMetricSpace`, since the canonical
> instance `ℝ≥0∞` is not an `EMetricSpace`. This is because `ℝ≥0∞` carries the order
> topology, which is distinct from the topology coming from `edist`."
> — `Mathlib/Analysis/Normed/Group/Defs.lean:152-155` and again at 164-167

and

> "NB. We do not demand that the topology is somehow defined by the enorm: for `ℝ≥0∞`
> (the motivating example behind this definition), this is not true."
> — docstring of `ContinuousENorm`, line ~104

That is a real mathematical obstruction, not a formalization artifact: on `ℝ≥0∞` the
order topology is compact and the `edist` topology is not. So the two norm hierarchies
are *not* redundant — but the fact that they can't be unified is itself evidence that
`ℝ≥0∞` is being asked to play two incompatible roles (see Part B).

**The size of the normed hierarchy.** 72 distinct classes in `Mathlib/` have "norm" in
their name. In `Mathlib/Analysis/Normed/Group/Defs.lean` alone there are 8 group-flavoured
classes generated by the 2×2×2 product of {semi, full} × {add, mul} × {comm, non-comm}:
`SeminormedAddGroup`, `SeminormedGroup`, `NormedAddGroup`, `NormedGroup`,
`SeminormedAddCommGroup`, `SeminormedCommGroup`, `NormedAddCommGroup`, `NormedCommGroup`
(lines 183-265). Each has an identical body up to `-x + y` vs `x⁻¹ * y`:

```
dist := fun x y => ‖x⁻¹ * y‖
dist_eq : ∀ x y, dist x y = ‖x⁻¹ * y‖ := by aesop
```

The header note at line 37-41 flags one more deliberate choice: "The normed group
hierarchy would lend itself well to a mixin design (that is, having `SeminormedGroup` and
`SeminormedAddGroup` not extend `Group` and `AddGroup`), but we choose not to for
**performance concerns**." So the extends-vs-mixin choice here is a compile-time-cost
decision, openly stated.

There is also a genuinely arbitrary convention pinned at line 30-36: `dist x y = ‖x⁻¹ * y‖`
rather than `‖x * y⁻¹‖`, justified by wanting left multiplication to be an isometry in
the Cayley graph of a free group. That is a real choice with a real reason, and it breaks
the left/right symmetry of the theory permanently.

### A.5 Does `to_additive` make the add/mul duplication free? No.

It makes it *cheap*, not free, and the leaks are visible.

**Leak 1 — the class bodies are still hand-written.** In
`Mathlib/Analysis/Normed/Group/Defs.lean`, `SeminormedAddGroup` (line 183) is written out
in full, and `SeminormedGroup` (line 194) is written out in full *and* tagged
`@[to_additive]` to link the two. Same for all four pairs. `to_additive` is not generating
the additive class from the multiplicative one here; both are spelled, and the attribute
only registers the correspondence so downstream lemmas can be transported.

**Leak 2 — the naming pressure runs the wrong way, producing primes.** Because the
additive name is the one people expect to be unprimed, the multiplicative theorem gets the
prime. `Mathlib/Analysis/Normed/Group/Basic.lean` is full of this:

- `norm_mul_le'` → `norm_add_le`
- `norm_nonneg'` → `norm_nonneg`
- `norm_one'` → `norm_zero`
- `norm_inv'` → `norm_neg`
- `abs_norm'` → `abs_norm`
- `coe_nnnorm'` → `coe_nnnorm`
- `toReal_enorm'` → `toReal_enorm`

Across `Mathlib/Analysis/Normed/` there are 188 primed top-level declarations out of
3319 — ~6%, and concentrated exactly in the group files. So the multiplicative theory
carries a permanent notational tax for existing.

**Leak 3 — the translation frequently can't be guessed.** In
`Mathlib/Analysis/Normed/Group/Basic.lean` alone, 89 `@[to_additive …]` attributes carry
an *explicit* target name or attribute list rather than letting the tool derive it. That's
89 hand-maintained name mappings in one file.

**Leak 4 — missing duals.** `Mathlib/Analysis/Normed/Group/Seminorm.lean` has
`AddGroupSeminorm`/`GroupSeminorm` and `AddGroupNorm`/`GroupNorm` as proper pairs, but
`NonarchAddGroupSeminorm` (line 88) and `NonarchAddGroupNorm` (line 115) have **no
multiplicative counterpart at all**. The ultrametric side of the theory exists only
additively. (Same file, line 36-38, notes a separate structural choice: Nonarch versions
deliberately do *not* extend the ordinary seminorms, "to avoid having a superfluous
`add_le'` field" — i.e. the extension lattice is being trimmed by hand for field-count
reasons.)

### A.6 Inner product spaces: the same trick, one level up

`Mathlib/Analysis/InnerProductSpace/Defs.lean:107`:

```
class InnerProductSpace (𝕜 E) [RCLike 𝕜] [SeminormedAddCommGroup E]
    extends NormedSpace 𝕜 E, Inner 𝕜 E where
  norm_sq_eq_re_inner : ∀ x, ‖x‖ ^ 2 = re (inner x x)
  conj_inner_symm, add_left, smul_left
```

**The norm is not derived from the inner product.** The module docstring (line 27-31) is
explicit and gives the reason:

> "Rather than defining the norm on an inner product space to be `√(re ⟪x, x⟫)`, we assume
> that a norm is given, and add a hypothesis stating that `‖x‖ ^ 2 = re ⟪x, x⟫`. This makes
> it possible to handle spaces where the norm is equal, but not defeq, to the square root
> of the inner product."

Identical move to `UniformSpace`-inside-`MetricSpace`, three floors up. And identically,
it forces an escape hatch: `PreInnerProductSpace.Core` (line 137) and
`InnerProductSpace.Core` (line 152) for building a norm *from* an inner product, with
`PreInnerProductSpace.toCore` / `InnerProductSpace.toCore` as adapters (lines 175, 185)
and the honest warning in their docstrings that "the `Norm` instance provided by
`InnerProductSpace.Core.norm` is propositionally but not definitionally equal to the
original norm". Plus a shouted caveat at line ~130: "Warning: Do not use this `Core`
structure if the space you are interested in already has a norm instance defined on it,
otherwise this will create a second non-defeq norm instance!"

Also worth noting as an *asymmetry against the lower tower*: there is no
`PseudoInnerProductSpace` / `InnerProductSpace` pair. The semi-vs-full axis, which below
is handled by class duplication (`PseudoMetricSpace`/`MetricSpace`,
`SeminormedGroup`/`NormedGroup`), is here handled by the *instance parameter*
`[SeminormedAddCommGroup E]` vs `[NormedAddCommGroup E]` — a mixin. So mathlib uses both
solutions to the same problem at different heights of the same tower. That is exactly the
kind of "unfinished migration" pattern worth flagging: two idioms for one distinction,
coexisting.

Positive-definiteness is likewise split: `PreInnerProductSpace.Core` has
`re_inner_nonneg`, `InnerProductSpace.Core` adds `definite`. So the semi/full distinction
*is* duplicated as classes on the `Core` side but not on the class side. Inconsistent with
itself.

**The real/complex split: `RCLike`.** `Mathlib/Analysis/RCLike/Basic.lean:60`. The
docstring says it plainly: "a typeclass intended to have only two instances: ℝ and ℂ."
This is a two-element universe formalized as a class, and the arbitrariness shows in the
axioms. The class carries `re : K →+ ℝ`, `im : K →+ ℝ`, and

```
I : K
I_re_ax : re I = 0
I_mul_I_ax : I = 0 ∨ I * I = -1
```

with the doc comment "Imaginary unit in `K`. **Meant to be set to `0` for `K = ℝ`.**" A
disjunctive axiom exists solely so that the degenerate case can be smuggled in. The design
intent, also stated: "the real case follows directly from the complex case by setting `re`
to `id`, `im` to zero and so on" — i.e. ℝ is being modelled as a degenerate ℂ rather than
the two being unified by anything structural.

`RCLike` also bundles a lot: `extends DenselyNormedField K, StarRing K, NormedAlgebra ℝ K,
CompleteSpace K`, and additionally carries `[toPartialOrder : PartialOrder K]` with
`le_iff_re_im`, scoped to `ComplexOrder`, plus `[toDecidableEq : DecidableEq K]` with the
comment "note we cannot put this in the `extends` clause". So there are two
instance-fields present purely to dodge elaborator limitations, and an order that is only
an instance inside a scope because ℂ's order is not the one anybody wants by default.

Downstream, the real case still gets its own lemma family anyway: 27 `real_inner_*`
declarations against 214 `inner_*`. So the `RCLike` abstraction does not fully pay for
itself at the lemma level — about an eighth of the inner-product API is respecialized to ℝ
by hand. **[speculation]** my guess is these exist because `re` disappears in the real case
and the `RCLike`-generic statement is clumsy to apply, but I did not find a comment saying
so.

### A.7 Part A, condensed

**Data that could be derived (all four for defeq/diamond reasons, all stated in source):**
topology inside `UniformSpace`; uniformity, bornology and `edist` inside
`PseudoMetricSpace`; the `PseudoMetricSpace` inside `SeminormedGroup`; the norm inside
`InnerProductSpace`.

**Derived that is arguably data:** `nnnorm` and `enorm` for seminormed groups are derived
(good), but `enorm` is primitive in the `ESeminormed*` hierarchy — and the reason (`ℝ≥0∞`'s
order topology ≠ its `edist` topology) is real. That one is not fixable by tidying; it's a
signal that `ℝ≥0∞` is overloaded.

**Arbitrary primitive choices:** `dist x y = ‖x⁻¹ * y‖` over `‖x * y⁻¹‖`; entourage-filter
presentation of uniformity; `RCLike.I` with a disjunctive axiom; conjugate-linear in the
*first* argument (`Mathlib/Analysis/InnerProductSpace/Defs.lean`, "Implementation notes").

**Missing duals:** no bornology on (pseudo-)emetric spaces; no `NonarchGroupSeminorm`
(ultrametrics are additive-only); no `Pseudo`/full split for `InnerProductSpace` matching
the one below it.

**Duplication a uniform design would not need:** ~72 lemma stems shared between `dist_`
and `edist_`, ~76 between `dist_` and `nndist_`, 42 across all three; 154 vs 89 for
`diam`/`ediam`; the entire additive/multiplicative mirror at ~6% primed names and 89
hand-written `to_additive` renames in a single file; ~82 uses of `replace{Uniformity,
Topology,Bornology}` that exist only to repair defeq.

**Two idioms for one distinction:** semi-vs-full is class-duplication in the metric and
normed layers, mixin (instance parameter) in the inner-product layer, and
class-duplication again on `InnerProductSpace.Core`. Extends-vs-mixin for the algebraic
base is decided by *compile performance*, per the source comment.

---

## Part B — the number zoo: ℝ≥0, ℝ≥0∞, EReal

### B.1 What each one actually is

**`NNReal`** = the subtype `{ r : ℝ // 0 ≤ r }` (`Mathlib/Data/NNReal/Defs.lean:60`).

The module docstring is unusually candid about the structural gap. It says ℝ≥0 is "a
conditionally complete linear ordered archimedean commutative semifield; **we have no
typeclass for this in mathlib yet**, so we define the following instances instead" — and
then lists seven: `IsOrderedRing`, `OrderedCommSemiring`, `CanonicallyOrderedAdd`,
`LinearOrderedCommGroupWithZero`, `CanonicallyLinearOrderedAddCommMonoid`, `Archimedean`,
`ConditionallyCompleteLinearOrderBot`. The very first thing in the zoo is an explicit
admission that the type's real structure has no name and is approximated by a pile.

Most instances come from the generic `{x : α // 0 ≤ x}` machinery in
`Mathlib/Algebra/Order/Nonneg/Ring.lean`, but the `Semifield` instance is deliberately
*re-derived by hand* (`Mathlib/Data/NNReal/Defs.lean:112`) because `Nonneg.semifield`
"will get unfolded a lot, and ends up inserting the non-reducible defeq
`ℝ≥0 = { x // x ≥ 0 }` in places where it needs to be reducible". A performance workaround
leaking into the algebraic API — same flavour of problem as Part A.

**`ENNReal`** = `WithTop ℝ≥0` (`Mathlib/Data/ENNReal/Basic.lean:100`).

**`EReal`** = `WithBot (WithTop ℝ)` (`Mathlib/Data/EReal/Basic.lean:35`).

Note the asymmetry right there: one adds a top to ℝ≥0, one adds both to ℝ. They are not
instances of a common construction.

### B.2 What each fails to have, and the substitute

**ℝ≥0 has no subtraction.** Substitute: truncation, exposed through `OrderedSub` rather
than `Sub`-as-group-op. `NNReal.sub_def` (`Defs.lean:747`) gives `r - p = Real.toNNReal (r - p)`,
i.e. `coe_sub_def : ↑(r - p) = max (r - p : ℝ) 0`. The consequence that propagates: the
coercion lemma `NNReal.coe_sub` (`Defs.lean:226`) carries a hypothesis `h : r₂ ≤ r₁`. So
every downstream rewrite through `↑(a - b)` needs a side condition. Division is fine here:
ℝ≥0 is a `Semifield` and inherits `0⁻¹ = 0` from ℝ.

**ℝ≥0∞ has no negation and no `GroupWithZero`.** Conventions, all stated in the
`Basic.lean` docstring: `0 * ∞ = ∞ * 0 = 0`; `a * ∞ = ∞` for `a ≠ 0`; subtraction "defined
as the minimal `d` such that `a ≤ d + b`", giving `∞ - ↑p = ∞` and `↑p - ∞ = ∞ - ∞ = 0`;
"note that there is no negation, only subtraction". Inversion is defined
non-constructively as `sInf { b | 1 ≤ a * b }` (`Basic.lean:174`) — and the source itself
flags this with an inline `-- RFC: redefine using pattern matching?`. That gives
`0⁻¹ = ∞` (`Inv.lean:52`) and `∞⁻¹ = 0` (`Inv.lean:55`), hence `∞/∞ = 0`
(`div_top`, `Inv.lean:333`), `0/0 = 0` (`zero_div`, `Inv.lean:343`), and
`div_zero (h : a ≠ 0) : a / 0 = ∞` (`Inv.lean:86`). `ENNReal.div_self` (`Inv.lean:505`)
needs **both** `a ≠ 0` and `a ≠ ∞`; the best unconditional statement is
`div_self_le_one : a / a ≤ 1` (`Inv.lean:396`).

`0 * ∞ = 0` is not local to ENNReal — it's baked into the generic
`WithTop.instMulZeroClass` (`Mathlib/Algebra/Order/Ring/WithTop.lean:29`), whose
definition needs `[DecidableEq α]` purely to test `if a = 0`. **The convention costs a
decidability hypothesis on every `WithTop` semiring.**

**EReal fails distributivity and any sane subtraction.** Multiplication is a hand-written
9-case match (`Basic.lean:133`), three of whose cases contain nested
`if 0 < y then … else if y = 0 then 0 else …`. Non-distributivity is *documented rather
than fixed* (`Operations.lean:29`): `⊥ = ⊥ + ⊤ = 1 * ⊥ + (-1) * ⊥ ≠ (1 - 1) * ⊥ = 0 * ⊥ = 0`.
Distributivity comes back only under sign hypotheses
(`EReal.left_distrib_of_nonneg_of_ne_top`). Subtraction gets the section header "Since
addition is badly behaved at some points, so is subtraction. There is no standard
algebraic typeclass involving subtraction that is registered on `EReal`, beyond
`SubNegZeroMonoid`" (`Operations.lean:334`), with `x - ⊤ = ⊥` and `⊥ - x = ⊥`
(`Operations.lean:339,343`).

The case explosion is admitted directly: `Mathlib/Data/EReal/Operations.lean:25` says only
`MulZeroOneClass` is available in `Basic.lean` "because a proof of associativity by hand
would have **125 cases**", and `CommMonoidWithZero` is deferred to `Inv.lean:146` where
it's obtained indirectly via an abs/sign characterisation.

### B.3 Where the source says *why*

Three conventions have real stated justifications, and they chain:

1. `Mathlib/Data/EReal/Operations.lean:20-22`: "addition is badly behaved at `(⊥, ⊤)` and
   `(⊤, ⊥)`, so this cannot be upgraded to a group structure. Our choice is that
   `⊥ + ⊤ = ⊤ + ⊥ = ⊥`, to make sure that the exponential and logarithm between `EReal`
   and `ℝ≥0∞` respect the operations." Checkable: `EReal.exp`
   (`Mathlib/Analysis/SpecialFunctions/Log/ERealExp.lean:39`) sends `⊥ ↦ 0`, `⊤ ↦ ∞` and
   satisfies `exp_add`, so `⊥ + ⊤ = ⊥` is exactly the image of `0 * ∞ = 0`.
2. Same docstring, next sentence: "the convention `0 * ∞ = 0` on `ℝ≥0∞` is **enforced by
   measure theory**." This is the root, and the only justification in the whole zoo stated
   as an external mathematical constraint rather than an internal convenience.
3. `Mathlib/Data/EReal/Inv.lean:198`: "We choose `0⁻¹ = 0` to guarantee several good
   properties, for instance `(a * b)⁻¹ = a⁻¹ * b⁻¹`." `EReal.inv` sends both `⊥` and `⊤`
   to `0` (`Inv.lean:200`), hence `a/⊥ = a/⊤ = 0` (`Inv.lean:333,336`).

So: EReal's addition convention is *derived from* ENNReal's multiplication convention,
which is *derived from* measure theory. That's a genuine dependency chain, not arbitrariness.

Two conventions are stated but **not** justified anywhere found: ENNReal's `∞ - ∞ = 0`
(asserted in the `Basic.lean` docstring and in `WithTop.sub`,
`Mathlib/Algebra/Order/Sub/WithTop.lean:37`), and EReal's `x - ⊤ = ⊥` / `⊥ - x = ⊥`.

### B.4 The clearest arbitrary choice in the zoo: two subtractions on `WithTop`

`Mathlib/Algebra/Order/Sub/WithTop.lean:19-23` notes that a *second, incompatible*
subtraction on `WithTop` lives in `Mathlib/Algebra/Order/AddGroupWithTop.lean`, setting
`-⊤ = ⊤`, "as this corresponds to the additivization of the usual convention `0⁻¹ = 0` and
is relevant in valuation theory". They don't clash only because the second is registered
for `AddCommGroup α`, which has no bottom element.

**The same construction carries two contradictory conventions, kept apart by a typeclass
accident rather than by design.** If anything in this study is a candidate for "this is
where the crystal cracks", it's this.

### B.5 Duplication, measured

Counting declared `theorem`/`lemma` base names inside
`Mathlib/Data/{NNReal,ENNReal,EReal}/`:

- NNReal 160, ENNReal 548, EReal 342
- shared NNReal ∩ ENNReal: **52**
- shared ENNReal ∩ EReal: **47**
- present in all three: **15**

The all-three set includes `coe_div`, `coe_inv`, `coe_natCast`, `coe_injective`,
`range_coe`, `lt_iff_exists_rat_btwn`, and the whole
`image_coe_{Icc,Ici,Ico,Iic,Iio,Ioc,Ioi,Ioo}` family — eight interval-image lemmas stated
three times each.

Verified triplicate-with-drift pairs, showing how hypothesis counts inflate as you go up:

- `ENNReal.div_self` (`ENNReal/Inv.lean:505`, needs `a ≠ 0`, `a ≠ ∞`)
  vs `EReal.div_self` (`EReal/Inv.lean:360`, needs `a ≠ ⊥`, `a ≠ ⊤`, `a ≠ 0`)
- `ENNReal.toReal_add` (`ENNReal/Real.lean:41`, two hypotheses)
  vs `EReal.toReal_add` (`EReal/Operations.lean:113`, **four** hypotheses)
- `add_sub_cancel_left` / `add_sub_cancel_right` in both
  (`ENNReal/Operations.lean:334,337`, `EReal/Operations.lean:427,431`)

Namespace sprawl: 29 files open `namespace ENNReal`, 29 `namespace NNReal`,
10 `namespace EReal`.

Some sharing *does* happen: the `WithTop` layer
(`Algebra/Order/{Ring,Sub,Monoid}/WithTop.lean`) carries the mul-zero and sub conventions
generically, and most ENNReal instances are `inferInstanceAs (… (WithTop ℝ≥0))`. But EReal
is `WithBot (WithTop ℝ)` and can't reuse any of it once sign enters — hence the
hand-written 9-case `mul`. **The duplication is exactly proportional to how far each type
strayed from a common construction.**

### B.6 Bridges are all junk-valued; no order isos between the types

- `NNReal.toReal` (`NNReal/Defs.lean:65`), `Real.toNNReal` (`Defs.lean:156`, = `max r 0`)
- `ENNReal.ofNNReal`, `ENNReal.toNNReal := WithTop.untopD 0`, `ENNReal.toReal`,
  `ENNReal.ofReal` (`ENNReal/Basic.lean:224-230`) — the docstring describes them as "all
  of which take the value zero wherever they cannot be the identity"
- `ENNReal.toEReal` (`EReal/Basic.lean:85`), `EReal.toReal` (`Basic.lean:220`, both
  infinities ↦ 0), `EReal.toENNReal` (`Basic.lean:696`, negatives ↦ 0, with
  `coe_toENNReal_eq_max : x.toENNReal = max 0 x` at `Basic.lean:743`)
- `ENat.toENNReal` (`Mathlib/Data/Real/ENatENNReal.lean:30`)

Every round-trip lemma is hypothesis-guarded: `ofReal_toReal (h : a ≠ ∞)`
(`ENNReal/Basic.lean:246`), `coe_toENNReal (hx : 0 ≤ x)` (`EReal/Basic.lean:734`). No
`OrderIso` between the three types was found; the only order isos are internal to ENNReal
(`OrderIso.invENNReal : ℝ≥0∞ ≃o ℝ≥0∞ᵒᵈ`, `orderIsoIicOneBirational`,
`orderIsoUnitIntervalBirational`, `ENNReal/Inv.lean:19-32`).

So the zoo is glued together by **junk values plus side conditions**, not by structure.

### B.7 The missing dual

There is no "ENNReal with −∞": grepping all of `Mathlib/` for `WithBot ℝ≥0` /
`WithBot NNReal` returns nothing. The interval `[-∞, 0]` has no type. The family is
asymmetric by construction.

The nearest thing to a uniform treatment is `EReal.recENNReal` (`EReal/Operations.lean:308`),
an eliminator presenting an EReal as ±(an ℝ≥0∞) — so "EReal ≅ signed ℝ≥0∞" is at least
usable as a *view*. It's used in practice (`Operations.lean:807`), and one of its
computation rules is still only a `proof_wanted` (`Operations.lean:326`).

### B.8 Is each one earning its keep?

**ℝ≥0∞ — yes, decisively.** It is the codomain of `MeasureTheory.Measure`
(`Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean:89`,
`FunLike (Measure α) (Set α) ℝ≥0∞`) and of `EDist.edist`
(`Mathlib/Topology/EMetricSpace/Defs.lean:54`). Its `CompleteLinearOrder` instance is
exactly what makes `iSup`/`iInf` of measures total with no side conditions. That
completeness *is* the point.

**ℝ≥0 — yes, but scruffily.** It's the coefficient type ℝ≥0∞ is built from and the
`LinearOrderedCommGroupWithZero` carrier. But `Mathlib/Data/NNReal/Basic.lean:24`
describes itself as "a bit of a random collection of results, and is a good target for
cleanup".

**EReal — the in-source case is thinner.** Its module header is mostly about coercions,
and the only stated design driver for its addition convention is compatibility with ℝ≥0∞
via exp/log.

### B.9 Speculation, flagged

The following are **hypotheses, not findings** — no source statement was found confirming
or denying them:

- **[speculation]** EReal exists mainly for limsup/liminf and signed integration, where
  ℝ≥0∞ can't hold negatives. If a `WithBot ℝ≥0∞`-shaped uniformity had been chosen from
  the start, much of the 9-case multiplication and the 125-case associativity problem
  would not exist.
- **[speculation]** The `sInf`-based `ENNReal.Inv` (with its own `RFC:` comment) looks like
  a case of something stored in a form chosen to make order-reversal obvious, at the cost
  of computability and definitional transparency. A by-cases definition would be both
  computable and defeq-friendly. Why it wasn't done that way is unknown.
- **[speculation]** `PseudoEMetricSpace` carrying no bornology (Part A) is probably because
  "bounded" and "finite diameter" come apart once `∞` is available, but no comment says so.
- **[speculation]** The 27 hand-written `real_inner_*` lemmas (Part A) exist because `re`
  vanishes in the real case and the `RCLike`-generic statement is clumsy to apply.

### B.10 Part B, condensed

**Arbitrary primitive choices:** two incompatible subtractions on `WithTop`, separated only
by which typeclass is in scope (B.4) — the single sharpest one. `∞ - ∞ = 0` and
`x - ⊤ = ⊥`, both unjustified in source. `EReal = WithBot (WithTop ℝ)` rather than a signed
ℝ≥0∞.

**Not arbitrary, and worth respecting:** `0 * ∞ = 0` is forced by measure theory, and
EReal's `⊥ + ⊤ = ⊥` is forced by wanting `exp`/`log` to be homomorphisms. That's a real
constraint chain a clean design still has to honour.

**Missing duals:** no `WithBot ℝ≥0`; no order isomorphisms linking the three types; only a
partial `recENNReal` view, with a `proof_wanted` still open.

**Data-vs-derived:** `ENNReal.Inv` as `sInf` is the one case where the choice of
*presentation* (rather than data/derived) visibly costs computability — flagged by the
authors themselves.

**Duplication a uniform design would not need:** 52 + 47 shared lemma names pairwise, 15
across all three, with hypothesis counts inflating as you climb (2 → 4 for `toReal_add`).
The only reason ENNReal is cheap is that it reuses `WithTop`; EReal pays full price
because it doesn't fit that construction.

---

## What ties A and B together

Two distinct failure sources, and it's worth not conflating them:

- **Part A's mess is almost entirely about definitional equality.** Topology-as-data,
  uniformity-as-data, `edist`-as-data, bornology-as-data, norm-as-data — every one is a
  field that mathematics says is derived, made into data so that the kernel sees one
  instance instead of two propositionally-equal ones. In a system where structures are
  compared propositionally, *all of it collapses*. The `replace*` helpers (~82 uses),
  the `Core` structures and their adapters, and the `Pseudo`/full class pairs are the
  visible tax.
- **Part B's mess is about totality.** Every truncation, junk value and convention exists
  so that an operation can be total rather than partial. `∞ - ∞ = 0`, `0 * ∞ = 0`,
  `0⁻¹ = ∞`, `EReal.toReal ⊥ = 0` — these are what "no partial functions" costs. The
  hypothesis-guarded round-trip lemmas are the interest payment.

They meet at exactly one point, and it's the most interesting finding in the whole study:
`ℝ≥0∞` is simultaneously the value type for `edist` and the motivating example of
`ContinuousENorm` — and it cannot be an `EMetricSpace` in the way its own `edist` would
suggest, "because `ℝ≥0∞` carries the order topology, which is distinct from the topology
coming from `edist`" (`Mathlib/Analysis/Normed/Group/Defs.lean:152-155`). The type that
exists to make the metric tower total is itself the one object the metric tower cannot
swallow.

