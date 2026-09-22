# Measure theory: where the crystal cracks

Study notes on mathlib's `Mathlib/MeasureTheory/`, specifically: how the measure-theoretic
hierarchy *bolts onto* the topological one rather than growing out of it.

Source read: `/home/me/git/rhizone/motif/langlands/.lake/packages/mathlib`, commit
`520045ab14e26149ee970e2e617ca04b09bde5d6` (2026-07-23), toolchain `leanprover/lean4:v4.32.1`.
Every claim below cites a file and declaration name. Anything not verified in source is marked
**[speculation]**.

---

## 0. The one-sentence version

`borel : TopologicalSpace α → MeasurableSpace α` is a functor that **loses almost all information**
and **does not preserve products**. Everything ad-hoc in mathlib's measure theory is downstream of
those two facts.

The information loss is a theorem in the library:
`PolishSpace.measurableEquivOfNotCountable`
(`Mathlib/MeasureTheory/Constructions/Polish/Basic.lean:1144`) — *any two uncountable standard
Borel spaces are Borel isomorphic*. So the measurable structure of ℝ, of ℝ¹⁰⁰, of Hilbert space, of
Cantor space, are all literally the same object. There is no way to "grow" measure theory out of
topology structure-preservingly, because the map to measurable structure is a cardinality
invariant and nothing more. Measure theory has to be bolted on; the only open question is how
neatly.

The product failure is also a theorem:
`prod_le_borel_prod` (`Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean:638`) gives only
`Prod.instMeasurableSpace ≤ borel (α × β)` — an inequality. Equality (`Prod.borelSpace`, line 656)
needs `[SecondCountableTopologyEither α β]`. Same for `pi_le_borel_pi` / `Pi.borelSpace` (lines 630,
644, the latter needing `[Countable ι]` and second-countable factors).

---

## 1. Two hierarchies, no shared abstraction — and they don't even agree on conventions

`TopologicalSpace` (`Mathlib/Topology/Defs/Basic.lean:73`) and `MeasurableSpace`
(`Mathlib/MeasureTheory/MeasurableSpace/Defs.lean:48`) are *structurally identical* designs:

- a class carrying one field `Set α → Prop` (`TopologicalSpace.IsOpen` / `MeasurableSpace.MeasurableSet'`),
  marked `protected`, with a docstring telling you to use the root-level unbundled version instead;
- a root-level `def IsOpen` (Topology, line 95) / `def MeasurableSet` (MS, line 64) that takes the
  space as an instance argument;
- scoped bracket notation for the non-canonical case: `IsOpen[t]` / `MeasurableSet[m]`;
- closure axioms as the remaining fields.

So the hypothesis that `MeasurableSet` is asymmetric for being a def-taking-the-space is **wrong** —
`IsOpen` is exactly the same shape. That parallelism is real and is the strongest evidence that a
shared abstraction *was* available and simply never taken.

What they do *not* share, despite being the same design:

**(a) Opposite order conventions.**

- `MeasurableSpace.le_def` (MS/Defs.lean:312): `a ≤ b ↔ a.MeasurableSet' ≤ b.MeasurableSet'`.
  Bigger = more measurable sets.
- `TopologicalSpace.le_def` (`Mathlib/Topology/Order.lean:150`): `t ≤ s ↔ IsOpen[s] ≤ IsOpen[t]`.
  **Reversed.** Bigger = *fewer* open sets.

Both are complete lattices built the same way (`giGenerateFrom.liftCompleteLattice`,
MS/Defs.lean:393) from a Galois insertion, but a reader carrying intuition from one gets the
direction of `⊔`, `⊥`, `⊤`, monotonicity lemmas, and every `mono` proof backwards in the other.
This is pure path dependence: nothing mathematical forces either choice.

**(b) Two vocabularies for one construction.** `MeasurableSpace.map f m` (MS/Basic.lean:60) is
defined by `MeasurableSet' s := MeasurableSet[m] (f ⁻¹' s)` — that is *exactly*
`TopologicalSpace.coinduced`. `MeasurableSpace.comap` is exactly `induced`. Both sides then prove
the same Galois connection under different names: `MeasurableSpace.gc_comap_map` (MS/Basic.lean:107)
vs `TopologicalSpace.gc_coinduced_induced` (`Mathlib/Topology/Order.lean:441`). Two names, two proofs,
one adjunction.

**(c) Six encodings of "collection of subsets closed under stuff", inside measure theory alone.**

| notion | encoding | location |
|---|---|---|
| `MeasurableSpace` | bundled class, predicate as field | `MeasurableSpace/Defs.lean:48` |
| `MeasurableSpace.DynkinSystem` | bundled structure, predicate as field | `MeasureTheory/PiSystem.lean:514` |
| `IsPiSystem` | unbundled `Prop` on `Set (Set α)` | `MeasureTheory/PiSystem.lean` |
| `IsSetSemiring` | unbundled `structure … : Prop` on `Set (Set α)` | `MeasureTheory/SetSemiring.lean:62` |
| `IsSetRing` | same | `MeasureTheory/SetSemiring.lean:70` |
| `IsSetAlgebra` | same | `MeasureTheory/SetAlgebra.lean:59` |

Same mathematical shape, split arbitrarily between "bundled type carrying the family" and
"predicate on a family". The split correlates with *whether the thing wants to be a typeclass*, not
with any mathematical difference. `DynkinSystem` exists only as scaffolding for the π-λ theorem and
for `OuterMeasure.caratheodory` (`OuterMeasure/Caratheodory.lean:176`, defined via
`caratheodoryDynkin.toMeasurableSpace`).

**(d) The one place where measure theory is genuinely cleaner.** σ-algebras are self-dual under
complement, so there is no `IsClosed` analogue, no `interior`/`closure` adjoint pair, no separation
axiom tower. `MeasurableSet.compl_iff` (MS/Defs.lean:91) is a `simp` lemma and duality is free.

**Is the symmetry exploited?** Only locally, as proof convenience — e.g.
`borel_eq_generateFrom_isClosed` (BorelSpace/Basic.lean:88) proves the closed-set generation
statement in four lines because complement is an involution, and `MeasurableSet.iInter`
(MS/Defs.lean:133) is literally `.of_compl` applied to `.iUnion`. There is **no** dualization
tactic, no `to_dual`-style attribute (topology has `@[to_dual_dont_translate]` on
`TopologicalSpace` itself, so that machinery exists in the library, just not here). So: exploited
tactically, never structurally. Note also the axiom choice `∅ / compl / ⋃ℕ` is arbitrary —
`univ / compl / ⋂ℕ` is equally primitive and the self-duality makes the choice *provably*
inessential, which is exactly the situation where a principled design would not have to pick.

---

## 2. The Borel bridge, and why `borelize` exists

Three notions, all in `BorelSpace/Basic.lean`:

- `borel α` (line 51) — the σ-algebra generated by open sets. A `def`, not an instance.
- `OpensMeasurableSpace` (line 103) — `Prop` class, field `borel_le : borel α ≤ ‹MeasurableSpace α›`.
- `BorelSpace` (line 110) — `Prop` class, field `measurable_eq : ‹MeasurableSpace α› = borel α`.

**The core design choice:** `MeasurableSpace` is *not* derived from `TopologicalSpace`. If it were
(`instance : MeasurableSpace α := borel α`), then `ℝ` would carry one σ-algebra structure by
definition and the whole dance disappears. Mathlib refuses, and the refusal is right: the same type
often wants a non-Borel σ-algebra (sub-σ-algebras in probability, the Lebesgue-completed algebra,
the trivial ⊥ in conditional-expectation arguments), and a global instance would make those
un-expressible without type synonyms.

The cost is that `BorelSpace` states a **propositional equality between two typeclass instances**.
That is precisely the shape that Lean's elaborator cannot use: when a downstream lemma's instance
argument is filled by TC search with `‹MeasurableSpace α›`, and your proof needs the term to be
syntactically `borel α` (to do induction on `generateFrom`, or to apply `borel_comap`,
`generateFrom_le`, …), a `Prop`-level equation does not help you. You would have to `rw` under
instance arguments, which is exactly the motion Lean hates.

`borelize` (`BorelSpace/Basic.lean:121-170`) is the escape hatch, and its implementation is the
tell. `Mathlib.Tactic.Borelize.borelToRefl` does:

1. `have := @BorelSpace.measurable_eq α _ _ _`
2. **`subst`** that equation, eliminating the `MeasurableSpace α` free variable entirely
3. `letI : MeasurableSpace α := borel α`

So it converts a propositional equality into a *definitional* one by substitution, after which
`BorelSpace α` holds by `⟨rfl⟩`. It is a manual, tactic-level `Prop`-to-defeq converter.

The diamond it dodges is visible in its own error message (line 152):

> `‹TopologicalSpace α› := … depends on … : MeasurableSpace α`, so `borelize` isn't available

i.e. `subst` fails whenever the topology instance itself mentions the measurable-space variable.
That is a real dependency cycle between the two hierarchies, and mathlib's answer is to refuse.

`OpensMeasurableSpace` exists as the weaker half so that most lemmas need only "open ⊆ measurable"
and don't force the σ-algebra to be exactly Borel — e.g. the big variable block at
BorelSpace/Basic.lean:224 takes `OpensMeasurableSpace α`, `OpensMeasurableSpace β`,
`BorelSpace γ`, `BorelSpace γ₂`: *four* instance slots with two different strengths, hand-tuned per
argument position. Counting mentions across `Mathlib/`: `BorelSpace` 761, `OpensMeasurableSpace`
310. That is over a thousand hypothesis slots whose only job is to relate two hierarchies.

### The second-countability tax, and `SecondCountableTopologyEither`

Because `borel` doesn't commute with products, "the Borel σ-algebra of α×β" and "the product of the
Borel σ-algebras" differ, and any lemma about a binary operation has to pick. Mathlib's answer is
`SecondCountableTopologyEither` (BorelSpace/Basic.lean:389):

```
class SecondCountableTopologyEither (α β : Type*) [TopologicalSpace α] [TopologicalSpace β] : Prop where
  out : SecondCountableTopology α ∨ SecondCountableTopology β
```

A typeclass whose content is a **disjunction**, with two deliberately overlapping instances
(lines 394, 398). This is a pure workaround: TC resolution can't branch on a disjunction, so the
disjunction is wrapped into a class so that resolution can find it from either side. Honest, and
obviously not what a clean design produces.

### An entire parallel algebra-compatibility hierarchy

`Mathlib/MeasureTheory/Group/Arithmetic.lean` declares **17** classes:
`MeasurableAdd`, `MeasurableAdd₂`, `MeasurableMul`, `MeasurableMul₂`, `MeasurablePow`,
`MeasurableSub`, `MeasurableSub₂`, `MeasurableDiv`, `MeasurableDiv₂`, `MeasurableNeg`,
`MeasurableInv`, `MeasurableConstVAdd`, `MeasurableConstSMul`, `MeasurableVAdd`, `MeasurableSMul`,
`MeasurableVAdd₂`, `MeasurableSMul₂`.

This is a shadow copy of `ContinuousMul` / `ContinuousAdd` / `ContinuousSMul` / …, and the module
docstring says exactly why the copy is *not* just a copy:

> "The reason for introducing these classes is that in case of topological space `α` equipped with
> the Borel σ-algebra, instances for `MeasurableMul₂` etc. require `α` to have a second countable
> topology."

That is the ₁/₂ split: `MeasurableMul` (both one-sided translations measurable) vs `MeasurableMul₂`
(the uncurried binary map measurable). Topology needs no such split — `ContinuousMul` gives you the
binary version for free, because the product topology *is* the topology of the product. Measure
theory has to split because the product σ-algebra is not the Borel σ-algebra of the product.
Confirmed by the instance pair: `ContinuousMul.measurableMul` (BorelSpace/Basic.lean:536) needs
nothing extra, `ContinuousMul.measurableMul₂` (line 606) needs `[SecondCountableTopology γ]`.

Also honest: a TODO in that docstring admitting `pow` and `smul` are handled inconsistently and
that `to_additive` cannot currently relate `MeasurablePow` to `MeasurableSMul₂`.

---

## 3. `Measure` is an `OuterMeasure` with two extra fields

`Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean:76`:

```
structure Measure (α : Type*) [MeasurableSpace α] extends OuterMeasure α where
  m_iUnion ⦃f : ℕ → Set α⦄ : (∀ i, MeasurableSet (f i)) → Pairwise (Disjoint on f) →
    toOuterMeasure (⋃ i, f i) = ∑' i, toOuterMeasure (f i)
  trim_le : toOuterMeasure.trim ≤ toOuterMeasure
```

So `μ s` is defined for **every** `s : Set α`, and the docstring states the trade plainly:

> "Given `μ : Measure α`, `μ s` is the value of the *outer measure* applied to `s`. This
> conveniently allows us to apply the measure to sets without proving that they are measurable. We
> get countable subadditivity for all sets, but only countable additivity for measurable sets."

**What it buys.** `μ s` is a total function; no `MeasurableSet s` argument threads through every
statement; `Measure α` gets `FunLike` (line 88) and therefore all the generic funlike/`gcongr`/
lattice machinery; monotonicity and countable subadditivity are unconditional.

**What it costs, and the clever mitigation.** Naively, carrying the outer measure as data would make
`Measure` under-determined: two measures agreeing on measurable sets could differ off them, so
`Measure.ext` on measurable sets would be false. The `trim_le` field is exactly the fix — it forces
the outer part to be the *canonical* (maximal) extension, making it derived data that happens to be
stored. `Measure.trimmed` (line 117) turns it into `μ.toOuterMeasure.trim = μ.toOuterMeasure`, and
`Measure.ext` (line 139) then works from measurable sets alone. This is a good pattern and worth
noting positively in the study: **redundant data made harmless by a field forcing its uniqueness.**

The residual cost is that `Measure` and `OuterMeasure` need a *shared* API surface, and mathlib
papers over it with a mixin whose docstring is an explicit admission
(`OuterMeasure/Defs.lean:61`):

> "This typeclass is used to unify some API for outer measures and measures."

`OuterMeasureClass` is duplication-management, not design.

The genuinely ad-hoc bit that falls out of "measure defined on all sets" is
**`toMeasurable`** (`MeasureSpaceDef.lean:326`), a measurable hull:

```
irreducible_def toMeasurable (μ : Measure α) (s : Set α) : Set α :=
  if h : ∃ t, t ⊇ s ∧ MeasurableSet t ∧ t =ᵐ[μ] s then h.choose else
    if h' : ∃ t, t ⊇ s ∧ MeasurableSet t ∧ ∀ u, MeasurableSet u → μ (t ∩ u) = μ (s ∩ u) then h'.choose
    else (exists_measurable_superset μ s).choose
```

Three nested `dite`s over three `Exists.choose`s, ordered by strength, sealed behind
`irreducible_def` so nobody can accidentally depend on which branch fired. This is a completely
undetermined choice *and* an arbitrary preference order among three inequivalent notions of "hull",
frozen into a definition. Every lemma about it (`subset_toMeasurable`, `measurableSet_toMeasurable`,
`measure_toMeasurable`, lines 332–347) is proved by `rw [toMeasurable_def]; split_ifs`.

`MeasureSpace` (line 355) is `class MeasureSpace (α) extends MeasurableSpace α where volume : Measure α`
— a *global canonical choice* of measure per type, `extends` the measurable space (so the classic
"is this `MeasurableSpace α` the one inside `MeasureSpace α`?" diamond is structural). Mathlib
knows and has written it down at `Measure/Haar/OfBasis.lean:296-307`:

> "This instance creates: a potential non-defeq diamond with the natural instance for
> `MeasureSpace (ULift E)` …; a diamond with the existing instance
> `MeasureTheory.Measure.instMeasureSpacePUnit`. However, we've decided not to refactor until one
> of these diamonds starts creating issues."

And the `volume` on a finite-dimensional inner product space is itself defined "using some
arbitrary choice of orthonormal basis" (same docstring) — an undetermined choice made canonical by
a separate theorem saying it didn't matter.

`Measure.trim` (`Measure/Trim.lean:35`) is worth flagging as a missing dual: there are two different
"restrictions" of a measure — to a subset (`Measure.restrict`) and to a sub-σ-algebra (`trim`) —
and only the first has notation. The `trim` docstring is honest about why it has to exist at all:

> "Since measures in mathlib have to be trimmed to the measurable space, `μ` itself cannot be a
> measure on `m`, hence the definition of `μ.trim hm`."

i.e. the `trim_le` field that fixed the ext problem is exactly what stops a measure from being
reusable across a σ-algebra inclusion.

---

## 4. The measurability predicate zoo

Six predicates for "this function is nice enough":

| predicate | definition site | shape |
|---|---|---|
| `Measurable` | `MeasurableSpace/Defs.lean:493` | preimage of measurable is measurable |
| `AEMeasurable` | `Measure/MeasureSpaceDef.lean:409` | `∃ g, Measurable g ∧ f =ᵐ[μ] g` |
| `NullMeasurableSet` | `Measure/NullMeasurable.lean:93` | `MeasurableSet` on a type synonym |
| `StronglyMeasurable` | `Function/StronglyMeasurable/Basic.lean` | pointwise limit of simple functions |
| `FinStronglyMeasurable` | same file, :1097 | ditto, with finite-measure supports |
| `AEStronglyMeasurable` / `AEFinStronglyMeasurable` | `…/AEStronglyMeasurable.lean` | a.e. versions |

**Why `StronglyMeasurable` exists.** Not, primarily, second-countability — that is the *derived*
characterisation. The definition is "pointwise limit of simple functions", and the module docstring
says the point is to be "a basis for the Bochner integral". The `AEStronglyMeasurable` docstring
calls it "the largest class of functions that can be integrated using the Bochner integral".
The coincidence lemmas:

- `stronglyMeasurable_iff_measurable` (Basic.lean:694) under
  `[PseudoMetrizableSpace β] [BorelSpace β] [SecondCountableTopology β]` — one-line proof.
- `stronglyMeasurable_iff_measurable_separable` (Basic.lean:707) drops second-countability in favour
  of `IsSeparable (range f)`.
- a.e. twin `aestronglyMeasurable_iff_aemeasurable` (AESM.lean:490), plus
  `aestronglyMeasurable_iff_aemeasurable_separable` and
  `aestronglyMeasurable_iff_nullMeasurable_separable` (:642 ff).

So it is duplication forced by the same root cause as everything else: `borel` doesn't play well
with anything, in this case with "the range of `f` is small". A Banach-space codomain is not
assumed second-countable, so `Measurable` into it is too weak to build an integral, and the library
needs a predicate that *directly* says "approximable by simple functions" rather than deriving it.
`Integrable` (`Function/L1Space/Integrable.lean:58`) is `AEStronglyMeasurable f μ ∧ HasFiniteIntegral f μ`,
so the predicate is load-bearing for ∫ and propagates everywhere downstream.

**Scale of the duplication.** Declaration counts inside each namespace block:
`StronglyMeasurable` 93, `AEStronglyMeasurable` 89, `NullMeasurableSet` 24,
`FinStronglyMeasurable` 12, `AEFinStronglyMeasurable` 13, plus the `AEMeasurable`/`Measurable` API
spread across `Group/Arithmetic.lean`, `Order/`, `Constructions/`. Verified quadruplication of a
single fact: `StronglyMeasurable.mul` (Basic.lean:395), `FinStronglyMeasurable.mul` (:1157),
`AEStronglyMeasurable.mul` (AESM.lean:300), `AEFinStronglyMeasurable.mul` (:890), with
`Measurable.mul` / `AEMeasurable.mul` adjacent at `Group/Arithmetic.lean:118` and `:131`. Roughly
**×6** on the arithmetic core. Each variant re-derives its own `.congr`, `.mono`, `.min`, `.max`,
`.norm`, `.indicator`.

**What is automated and what isn't.** `@[to_additive]` handles mul→add; `@[to_fun]`
(`Mathlib/Tactic/ToFun.lean`, ~400 uses) converts point-free statements to pointwise ones. There is
**no attribute generating the AE version from the non-AE version**, and none generating the strong
version from the plain one. The entire cross-variant axis is hand-written. **[speculation]** that
looks like the single largest mechanisable win in this area, but I have not checked whether the
a.e. transfer is uniform enough to be a real metaprogram.

The library's other answer is tactic automation rather than structural unification: the
`measurability` attribute/tactic (`Mathlib/Tactic/Measurability.lean`) is an `aesop` wrapper, and
its own docstring notes it now delegates function-measurability to `fun_prop` and that the
attribute is kept "for backward compatibility with the earlier implementation". So: an `aesop` set,
a `fun_prop` discharger, and a legacy attribute, all to paper over a predicate explosion.

**`AEMeasurable.mk` and the baked-in choice.** `AEMeasurable.mk` (MeasureSpaceDef.lean:434) is bare
`Classical.choose`, with `measurable_mk` / `ae_eq_mk` as its two `choose_spec` projections;
`AEStronglyMeasurable.mk` (AESM.lean:170) is identical. `.mk f` appears across ~271 files. But
nothing depends on canonicity, because the representative is always discharged immediately: every
consumer routes through `ae_eq_mk` and a congruence lemma, and the integration layer quotients it
away outright (`AEEqFun`, then `∫` landing in the quotient before doing anything). There is no
`mk_eq` uniqueness lemma and none is needed. **This is the cleanest thing in the chapter**: an
undetermined choice that is properly firewalled by a quotient. Worth holding up as the positive
pattern.

**The `ae` filter.** `MeasureTheory.ae` (`OuterMeasure/AE.lean:47`) is defined for any
`OuterMeasureClass` via `Filter.ofCountableUnion`, `deriving CountableInterFilter`. It is genuinely
elegant and genuinely thin: `mem_ae_iff : s ∈ ae μ ↔ μ sᶜ = 0` and
`ae_iff : (∀ᵐ a ∂μ, p a) ↔ μ {a | ¬p a} = 0` are both `Iff.rfl`, so proofs drop through the
abstraction constantly. Its own implementation notes concede the leak:

> "All notation introduced in this file reducibly unfolds to the corresponding definitions about
> filters, so generic lemmas about `Filter.Eventually` … apply. However, we restate some lemmas
> specifically for `ae`."

Where it fails is anything quantitative — the filter cannot express "and the measures agree on
intersections", which is exactly why `toMeasurable` is the `dite` cascade described in §3.

**`NullMeasurableSet`: duplication caused by pretty-printing.** This is the most instructive
confession in the whole area. `NullMeasurableSpace α μ` (NullMeasurable.lean:70) is a type synonym
(`def … := α`, `@[nolint unusedArguments]`) carrying the completed σ-algebra, and
`NullMeasurableSet s μ` is literally `@MeasurableSet (NullMeasurableSpace α μ) _ s`. The design
*was* reuse-by-defeq, and it worked — `MeasurableSet.union` etc. apply directly. Then
(Implementation notes, lines 46–53):

> "However, these lemmas output terms of the same form `@MeasurableSet (NullMeasurableSpace α μ) _ _`.
> While this is definitionally equal to the expected output `NullMeasurableSet s μ`, it looks
> different and may be misleading. So we copy all standard lemmas about measurable sets to the
> `MeasureTheory.NullMeasurableSet` namespace and fix the output type."

24 lemmas written out — `NullMeasurableSet.compl := MeasurableSet.compl h`, etc. — each a one-line
eta of a definitional identity, existing purely so the goal *displays* correctly. Perfect evidence
that definitional reuse does not, in practice, eliminate duplication: the human-facing surface has
its own conservation law.

And yes, the whole variant is downstream of "mathlib chose not to complete measures by default":
`Measure.completion` (NullMeasurable.lean:454) is just μ reinterpreted on the synonym,
`coe_completion : ⇑μ.completion = μ` and `ae_completion : ae μ.completion = ae μ` are both `rfl`
(:474). Completion is used ~56 times repo-wide — a corner, not a path.

Two more honest comments: an identical `-- TODO: fun_prop cannot use lemmas with a condition
quantifying over the function` at Basic.lean:604 *and* AESM.lean:423 (the same TODO copied across
the variant boundary — the duplication reproducing itself), and a triplicated "Note that this is
not true without further second-countability assumptions" at Basic.lean:500/514/525.

`MeasurableEmbedding` / `MeasurableEquiv` (`MeasurableSpace/Embedding.lean:60`, `:179`) are *not*
part of the zoo — structures, no AE/strong/fin variants.

---

## 5. Integrals: five surfaces, not three

`∫⁻` (lintegral), `∫⁻ x in s` (setLIntegral), `∫` (Bochner), `∫ x in s` (setIntegral),
`∫ x in a..b` (intervalIntegral). The two "set" ones are notation only — `∫ x in s, f x ∂μ`
elaborates to `integral (μ.restrict s) f` (`Integral/Bochner/Basic.lean:171-179`) — but they carry
separately-named lemma families, so in practice they are their own surfaces.

Distinct top-level name-stems (floor counts, from the listed files only):
`lintegral_*` 116, `setLIntegral_*` 47, `integral_*` (Bochner) 97, `setIntegral_*` 46,
`integral_*` in the `intervalIntegral` namespace 151.

Stem overlaps (identical name after stripping the prefix): lintegral ∩ Bochner **30**
(`congr_ae, mono, mono_ae, const, const_mul, mul_const, indicator, map, map_equiv, smul_measure,
add_measure, finsetSum, dirac, singleton, trim, trim_ae, tsum, sub, zero, zero_measure, unique,
of_isEmpty, subtype_comap, …`); Bochner ∩ intervalIntegral **21**; setIntegral ∩ intervalIntegral
**12**; lintegral ∩ intervalIntegral **12**; Bochner ∩ setIntegral **14**; setLIntegral ∩ lintegral **22**.

Matched families, checked:

- **congruence**: `lintegral_congr_ae` / `integral_congr_ae` / `setIntegral_congr_ae` /
  `intervalIntegral.integral_congr` (`IntervalIntegral/Basic.lean:1076` — the last is a differently
  shaped cousin, stated on `EqOn f g [[a,b]]` and internally weakened to `Ioc`).
- **dominated convergence**: `tendsto_lintegral_of_dominated_convergence`
  (`Lebesgue/DominatedConvergence.lean:46`, plus a primed `AEMeasurable` variant at :61) vs
  `tendsto_integral_of_dominated_convergence` (`Integral/DominatedConvergence.lean:57`) plus
  `tendsto_integral_filter_of_dominated_convergence` (:67). intervalIntegral has no DCT of its own,
  only re-derived consequences.
- **monotone convergence**: `lintegral_iSup` (`Lebesgue/Add.lean:34`) + `lintegral_iSup'` (:96) +
  `lintegral_iSup_ae` (:128) + `lintegral_iSup_directed_of_measurable` (:152) +
  `lintegral_iSup_directed` (:174), mirrored downward in `Lebesgue/Sub.lean:51-107`. ~9 statements
  of one theorem, differing only in Measurable vs AEMeasurable vs ae-monotone vs directed index.
  **No Bochner MCT** — that asymmetry is genuine and mathematical (a Banach space has no `⨆`).
- **Fubini/Tonelli**: `lintegral_prod` and `integral_prod` are honestly colocated in
  `Integral/Prod.lean`.
- **junk-value lemmas**: `integral_undef` (`Bochner/Basic.lean:202`) restated as
  `intervalIntegral.integral_undef` (`IntervalIntegral/Basic.lean:709`), a `nonrec theorem` whose
  proof is one rewrite. Same for `integral_non_aestronglyMeasurable`.

**[speculation]** the interval↔set duplication is thin (`nonrec` + one rewrite); the
lintegral↔Bochner duplication is irreducible because the codomains are different algebraic objects.
That reading comes from proof bodies, not from any source comment.

### Junk values

`Bochner/Basic.lean:155`:

```
irreducible_def integral (μ : Measure α) (f : α → G) : G :=
  if _ : CompleteSpace G then (if hf : Integrable f μ then L1.integral (hf.toL1 f) else 0) else 0
```

**Two** junk branches: not integrable → 0, and **codomain not complete → 0**
(`integral_of_not_completeSpace`, :213). The module header states the convention twice (:22, :145)
and **never argues for it** — no docstring justifies the choice anywhere I found. What it buys is
visible in proofs: `integral_undef` is used as a case-split closer at
`Bochner/Basic.lean:496, 643, 724, 961, 1035, 1271` — hypothesis-free statements stay true because
both sides collapse to 0.

`∫⁻` has **no** junk branch: it is a total `⨆` over simple functions below `f`
(`Lebesgue/Basic.lean:48`), defined for every `f : α → ℝ≥0∞`, measurable or not. That is why
measurability hypotheses on the ℝ≥0∞ side appear only where mathematically load-bearing. Concrete
contrast worth keeping: the *totality* is bought by the codomain being a complete lattice, not by a
convention.

### Orientation: what `a..b` buys and breaks

`IntervalIntegral/Basic.lean:656`:

```
def intervalIntegral (f : ℝ → E) (a b : ℝ) (μ : Measure ℝ) : E :=
  (∫ x in Ioc a b, f x ∂μ) - ∫ x in Ioc b a, f x ∂μ
```

The header (lines 19–42) is the best "why" comment in the whole area:

> "In order to avoid `if`s in the definition, we define `IntervalIntegrable f μ a b` as
> `IntegrableOn f (Ioc a b) μ ∧ IntegrableOn f (Ioc b a) μ`. For any `a`, `b` one of these intervals
> is empty… This way some properties can be translated from integrals over sets without dealing with
> the cases `a ≤ b` and `b ≤ a` separately."

and on half-open vs closed:

> "this way `∫ x in a..b + ∫ x in b..c = ∫ x in a..c` holds whenever `f` is integrable on each
> interval; in particular, it works even if the measure `μ` has an atom at `b`; this rules out
> `Set.Ioo` and `Set.Icc` intervals"

So `Ioc` is chosen *precisely* to keep additivity hypothesis-light: `integral_add_adjacent_intervals`
(:1094) needs no ordering at all, and reduces to a set identity
`Ioc a b ∪ Ioc b c ∪ Ioc c a = Ioc b a ∪ Ioc c b ∪ Ioc a c` (:1088). `integral_symm` (:683) and
`integral_same` (:681) are free (`sub`-swap, `sub_self`).

**What it breaks: monotonicity and positivity.** The `section Mono` block declares
`variable (hab : a ≤ b) … include hab` before `integral_mono_ae_restrict` / `integral_mono_ae` /
`integral_mono_on`; every proof is `simpa only [integral_of_le hab] using setIntegral_mono_…`.
`integral_mono_interval` needs three order hypotheses. Sign facts route through the unordered
interval: `norm_integral_eq_norm_integral_uIoc`, `abs_integral_eq_abs_integral_uIoc`,
`integral_cases` (the value lies in `{I, -I}`), and the tell-tale
`intervalIntegral_eq_integral_uIoc` (:690) = `(if a ≤ b then 1 else -1 : ℝ) • ∫ x in Ι a b`.
**The `if` the header proudly avoided in the definition reappears as a lemma.** It also forces
`wlog hab : a ≤ b` scaffolding in `integral_Iic_sub_Iic`, `integral_Ioi_sub_Ioi'`,
`integral_Iio_sub_Iio'`, `integral_Ici_sub_Ici'` (:1146–1215).

This is a clean case of **conserved asymmetry**: the orientation has to be paid for somewhere, and
the choice is only *where*.

### ℝ≥0∞ arithmetic

Conventions documented at `Mathlib/Data/ENNReal/Basic.lean:44-51`: `0 * ∞ = 0`, `a * ∞ = ∞` for
`a ≠ 0`; truncated subtraction `a - b` := least `d` with `a ≤ d + b`, so `↑p - ∞ = ∞ - ∞ = 0` and
there is no negation. What it buys, per the same block: `ℝ≥0∞` becomes a canonically ordered
commutative semiring, so `gcongr`, `iSup` manipulation, `tsub` lemmas and `Monotone` automation all
apply uniformly, and `∫⁻` is total.

What it costs:

- `lintegral_const_mul` fans out into four: `:379` (needs `Measurable f`), `lintegral_const_mul''`
  `:400` (only `AEMeasurable`), `lintegral_const_mul_le` `:407` (hypothesis-free **inequality**,
  because equality genuinely fails), `lintegral_const_mul'` `:418` (equality back from `r ≠ ∞`, by
  multiplying through by `r⁻¹`, with a `r = 0` case split forced by `0 * ∞ = 0`). Mirrored for
  `lintegral_mul_const`.
- `lintegral_sub` (`Lebesgue/Sub.lean:32`) needs `∫⁻ g ≠ ∞` *and* `g ≤ᵐ f`; otherwise only
  `lintegral_sub_le` (:46). The proof works by *adding back* (`tsub_add_cancel_of_le`).
- `lintegral_iInf` needs `∫⁻ f 0 ≠ ∞`; only the upward MCT is unconditional.
- 48 occurrences of `≠ ∞` across the 8 `Lebesgue/` files.
- The ℝ≥0∞→ℝ bridge is its own tax: 76 `toReal`/`ofReal` mentions in `Bochner/Basic.lean`, with
  `integral_eq_lintegral_pos_part_sub_lintegral_neg_part` (:454) showing that a real Bochner
  integral *is* a truncated difference of two lintegrals — the `∞ − ∞ = 0` weirdness quarantined
  behind `Integrable`.

### The blowup mathlib actually noticed

`IntervalIntegral/FundThmCalculus.lean:64-67`:

> "We use a typeclass `intervalIntegral.FTCFilter` to make Lean automatically find `la`/`lb` based on
> `s`/`t`. This way we can formulate one theorem instead of `16` (or `8` if we leave only non-trivial
> ones…)"

An explicit, quantified admission of combinatorial blowup, plus a bespoke typeclass invented to
dodge it. Note it contains the blowup *only* for FTC; nothing analogous exists for the
mono/congr/additivity families, which is why those genuinely are restated per surface.

And the rare case of naming the counterexample rather than just carrying the hypothesis,
`Lebesgue/Basic.lean:306` (repeated at :334 and :340):

> "The measurability assumption is necessary, otherwise there are counterexamples: for instance, the
> conclusion fails if `f` is the characteristic function of a Vitali set."

---

## 6. The tower under `∫`: five incarnations of one function

The construction chain, bottom to top:

1. **`MeasureTheory.SimpleFunc`** (`Function/SimpleFunc.lean:45`) — a bundled `structure` with
   `toFun : α → β` (data), `measurableSet_fiber'` (Prop), `finite_range' : (Set.range toFun).Finite`
   (Prop). Finiteness of the range is a **proposition, not data**: there is no stored `Finset`. The
   `Finset` you compute with, `SimpleFunc.range`, is `f.finite_range.toFinset` — reconstructed from
   the proof via choice. That is a "data vs derived" inversion worth noting: the natural data
   presentation (a `Finset` of values + a measurable partition) is discarded in favour of a function
   plus a finiteness proof, and choice is used to get it back.
2. **`AEEqFun`** (`Function/AEEqFun.lean:103`) — `Quotient (μ.aeEqSetoid β)`, a setoid *on the
   subtype* `{f // AEStronglyMeasurable f μ}`. So L⁰ is quotient-of-subtype.
3. **`MemLp` / `eLpNorm`** (`Function/LpSeminorm/Defs.lean:68, 77, 85, 121`) — `Memℒp` has been
   renamed `MemLp`, and it is a bare `And`: `AEStronglyMeasurable f μ ∧ eLpNorm f p μ < ∞`. So `.1`
   / `.2` appear in proofs everywhere instead of named projections.
4. **`MeasureTheory.Lp`** (`Function/LpSpace/Basic.lean:89`) — an `AddSubgroup (α →ₘ[μ] E)` with
   carrier `{f | eLpNorm f p μ < ∞}`. Subtype **of** the quotient, not quotient of a subtype.
5. **`Lp.simpleFunc`** (`SimpleFuncDenseLp.lean:370`) — an `AddSubgroup (Lp E p μ)` whose carrier is
   an *existential* `{f | ∃ s : α →ₛ E, AEEqFun.mk s _ = f}`, so recovering a representative is
   `toSimpleFunc f := Classical.choose f.2` (:497). Element equality is `Subtype.ext ∘ Subtype.ext`
   (`simpleFunc.eq'`, :393) — two nested subtypes.
6. **The integral**: `SimpleFunc.integral` (`Bochner/L1.lean:194`) → `L1.SimpleFunc.integral` (:418)
   → `L1.SimpleFunc.integralCLM` (:451) → `L1.integralCLM'` (:529, a `ContinuousLinearMap.extend`)
   → `L1.integral` (:538) → `MeasureTheory.integral` (`Bochner/Basic.lean:156`).

**One integrable `f : α → ℝ` simultaneously exists as** the raw function; `AEEqFun.mk f _`;
`hf.toL1 f` (`L1Space/AEEqFun.lean:169`); if simple, `SimpleFunc.toLp f hf`
(`SimpleFuncDenseLp.lean:458`); and the `α →ₛ ℝ` itself. Glue: `Lp.instCoeFun`
(`LpSpace/Basic.lean:140`) is a coercion composed of two coercions. Round-trips are only a.e.:
`toSimpleFunc_toLp : toSimpleFunc (toLp f hfi) =ᵐ[μ] f` (:532), **not** `=`.

The integrability predicate is quadruplicated too: `MeasureTheory.Integrable`
(`L1Space/Integrable.lean:58`), `MemLp f 1 μ`, and `AEEqFun.Integrable` (`L1Space/AEEqFun.lean:48`,
defined as `Integrable ⇑f`), bridged by `memLp_one_iff_integrable`, `AEEqFun.integrable_coeFn`,
`AEEqFun.integrable_iff_mem_L1` (:72). Four names for one idea.

**`AEEqFun.cast` is a junk-value hack in its own right** (`AEEqFun.lean:130`). It is not
`Quotient.out`; it is a `dite`:

> "We ensure that if `f` has a constant representative, then we choose that one."

If `∃ b, f = mk (const α b)` it returns that constant, else `AEStronglyMeasurable.mk` of
`Quotient.out`. A deliberate special case so constants behave well on the nose; the price is that
every fact about `cast` (e.g. `AEEqFun.stronglyMeasurable`, :138) is proved by `split_ifs`. Note
this is a *representative-picking* choice that was deliberately made non-canonical-but-nicer, i.e.
the opposite of the firewalled `AEMeasurable.mk`.

### The layering is visible to users, and it's documented policy

- `Bochner/Basic.lean` has a "Notes" section telling users what to do "if the API for the Bochner
  integral is not enough": step 1 is literally *"First go to the `L¹` space"*, step 3 *"Show that the
  property holds for all simple functions `s` in `L¹` space"*, naming
  `L1.norm_of_fun_eq_lintegral_norm` and `L1.integral_coe_eq_integral` as conversions. The
  scaffolding **is** the documented escape hatch.
- Three-versions-per-lemma is stated policy, `LpSeminorm/Defs.lean:57`:
  > "for a given property, we prove it for `eLpNorm'` and `eLpNormEssSup` when it makes sense,
  > deduce it for `eLpNorm`, and translate it in terms of `MemLp`."
  Instantiated as `eLpNorm'_add_le` / `eLpNormEssSup_add_le` / `eLpNorm_add_le` / `MemLp.add`
  (`TriangleInequality.lean:29, 46, 52, 137`). `eLpNorm'` carries its own warning: *"this is a
  purely auxiliary quantity; lemmas about `eLpNorm'` should only be used to prove results about
  `eLpNorm`."*
- `LpSpace/Basic.lean:40`: *"Since `Lp` is defined as an `AddSubgroup`, dot notation does not work.
  Use `Lp.Measurable f` … instead of the non-working `f.Measurable`."* The encoding choice billed
  directly to the user.

### The `p = 0` / `p = ∞` case split

`eLpNorm f p μ = if p = 0 then 0 else if p = ∞ then eLpNormEssSup f μ else eLpNorm' f p.toReal μ`.
Consequences: `eLpNorm_exponent_zero` and `memLp_zero_iff_aestronglyMeasurable`
(`LpSeminorm/Basic.lean:71, 74`) — `MemLp f 0 μ` degenerates to "is a.e. strongly measurable", so
`Lp E 0 μ` is all of L⁰. The `p ≠ 0` / `p ≠ ∞` hypothesis pair rides on ~15 lemmas in that one file.
The norm on `Lp` needs `Fact (1 ≤ p)` (`LpSpace/Basic.lean:386`) — a typeclass used to smuggle a
numeric side condition through instance resolution. And there is a newer `lpNorm`
(`LpSeminorm/Defs.lean:145`) with a **second** junk layer:
`if AEStronglyMeasurable f μ then (eLpNorm f p μ).toReal else 0`, docstring *"This is well-defined
only if `MemLp f p μ`. Otherwise, it equals `0`."*

### The best honest comment in the whole chapter

`SimpleFuncDenseLp.lean:396`:

> "If `Lp.simpleFunc E p μ` were defined as a `𝕜`-submodule of `Lp E p μ`, then the next few lemmas,
> putting a normed `𝕜`-group structure on `Lp.simpleFunc E p μ`, would be unnecessary. But instead,
> `Lp.simpleFunc E p μ` is defined as an `AddSubgroup` of `Lp E p μ`, which does not permit this
> (but has the advantage of working when `E` itself is a normed group, i.e. has no scalar action)."

And the bill is paid immediately: `simpleFunc.smul`, `simpleFunc.module`,
`simpleFunc.isBoundedSMul`, `simpleFunc.normedSpace` (:408–449) are `protected def`s deliberately
**not** instances, activated only by `attribute [local instance]` inside that file, noted as "used
only in the construction of the Bochner integral". One level up the same tension produces
`LpSubmodule` (`LpSpace/Basic.lean:423`), a duplicate of `Lp` carrying the scalar action, with
`coe_LpSubmodule` as the `rfl` bridge.

This is the generality-vs-structure fork in its purest form: the weaker bundling covers more cases
and costs a hand-written structure transfer at every use site.

**[speculation]** I could not find a docstring saying why `Lp` is subtype-of-quotient rather than
quotient-of-subtype. My guess is that `AddSubgroup` inherits all algebraic instances from
`AEEqFun` for free, where quotient-of-subtype would need a fresh `Quotient.lift` per operation.
Unverified.

---

## 7. Synthesis — the catalogue

**Arbitrary primitive choices**
- σ-algebra axioms `∅ / compl / ⋃ℕ` where `univ / compl / ⋂ℕ` is equally primitive, and self-duality
  makes the choice provably inessential.
- Order convention on `MeasurableSpace` opposite to `TopologicalSpace`, for no reason.
- `Ioc` in `intervalIntegral`, chosen (with a stated argument) to make additivity cheap.
- The orientation-as-signed-difference definition of `∫ a..b`.
- `volume` on an inner product space defined from an arbitrary orthonormal basis.
- The branch order inside `toMeasurable`'s three-way `dite`.

**Missing duals / missing structure**
- No `TopologicalSpace`/`MeasurableSpace` common abstraction, despite identical designs.
- `map`/`comap` vs `coinduced`/`induced`: one adjunction, two names, two proofs.
- Six encodings of "family of subsets closed under operations", arbitrarily split between bundled
  and unbundled.
- No Bochner MCT (this one is genuine mathematics, not design).
- `Measure.restrict` has notation; `Measure.trim` (restriction along a σ-algebra inclusion) does not.
- No dualization mechanism exploiting σ-algebra self-duality, although topology has `to_dual`
  machinery in the library.

**Duplication a uniform design wouldn't need**
- ~6 measurability predicates × ~90 lemmas each on the arithmetic core, hand-written, no transfer
  attribute for the AE axis.
- 17 `Measurable*` algebra classes shadowing the `Continuous*` ones, with an extra ₁/₂ split that
  topology doesn't need.
- ~30 stem-identical lemmas between `∫⁻` and `∫`; ~21 between `∫` and `∫ a..b`.
- 24 `NullMeasurableSet` lemmas that are eta-expansions of definitionally identical
  `MeasurableSet` lemmas, written purely for display.
- `eLpNorm'` / `eLpNormEssSup` / `eLpNorm` / `MemLp` four-fold restatement, as stated policy.
- `Integrable` / `MemLp _ 1` / `AEEqFun.Integrable`, plus `Lp` / `LpSubmodule`.

**Data that could've been derived (or vice versa)**
- `Measure` stores an `OuterMeasure` that `trim_le` forces to be determined — redundant data made
  harmless. The *good* pattern.
- `SimpleFunc` stores a function + a finiteness `Prop`, then recovers the `Finset` by choice —
  arguably the data/Prop choice backwards.
- `MeasurableSpace` is *deliberately not* derived from `TopologicalSpace`, and 1071 `BorelSpace` /
  `OpensMeasurableSpace` hypothesis slots are the bill.

**Junk-value conventions**
- `∫ f = 0` when not integrable — asserted, never argued, and doubled by `∫ f = 0` when the codomain
  isn't complete.
- `lpNorm` = 0 when not a.e. strongly measurable.
- `eLpNorm f 0 μ = 0`, making `Lp E 0 μ` = all of L⁰.
- ℝ≥0∞'s `0 * ∞ = 0` and truncated subtraction (these buy a canonically ordered semiring, which is a
  real and stated payoff, and cost ~48 `≠ ∞` hypotheses in `Lebesgue/` alone).
- `AEEqFun.cast` preferring a constant representative when one exists.
- `∫⁻` has **no** junk convention — the only integral that doesn't, because its codomain is a
  complete lattice.

**Why each happened**
- *Diamond avoidance*: `BorelSpace` as a `Prop` rather than a derived instance; `borelize` as the
  manual `Prop`→defeq converter; `SecondCountableTopologyEither` as a disjunction-in-a-class; the
  acknowledged-and-parked `MeasureSpace` diamonds in `Haar/OfBasis.lean`.
- *Defeq*: `NullMeasurableSpace` as a type synonym (reuse achieved, then undone by display
  concerns); `AEEqFun.cast`'s constant branch.
- *Mathematics, not design*: no Bochner MCT; `StronglyMeasurable` existing at all;
  `Measurable*₂` classes needing second-countability.
- *Path dependence*: the order-convention mismatch; `map`/`comap` naming; the `measurability`
  attribute kept "for backward compatibility".
- *Deliberate, argued trade*: `Ioc` intervals; `Lp.simpleFunc` as `AddSubgroup`; `Measure` as
  `OuterMeasure + trim_le`.

**The one thing that is actually crystalline**, and worth keeping as the model: `AEMeasurable.mk`
makes an undetermined choice, and it costs nothing, because the choice is discharged into a
quotient (`AEEqFun`) before any statement is made about it. No uniqueness lemma is needed and none
exists. Undetermined choices are fine exactly when a quotient eats them; every other arbitrary
choice in this chapter is one that never got eaten.
