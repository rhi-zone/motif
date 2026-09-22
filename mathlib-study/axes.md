# The axis catalogue — first draft

A catalogue of the symmetry axes implicit in the eight mathlib studies in this directory,
stated precisely enough to *reflect concepts across* and look for gaps.

**Sources.** The eight study files in `mathlib-study/`: `algebra.md`, `order.md`,
`collections.md`, `topology.md`, `continuity-and-limits.md`, `tower-and-numbers.md`,
`measure.md`, `category-foundations.md`. All of them read
`langlands/.lake/packages/mathlib` at `520045ab14e26149ee970e2e617ca04b09bde5d6`
(2026-07-23). Every mathlib path and count below is cited *through* one of those files;
this document read no mathlib source of its own.

**Speculation policy.** The eight files mark their own speculation and this file carries
those marks forward. Separately: **the classification in this document — which axes are the
same axis, what the group structure is, what counts as independent — is my synthesis, not
something any of the eight files states.** It is reasoning over their evidence, not a
finding read from source. Treat §0, §1.0, §8 and §6 as analysis to be attacked, not as
settled. Individual claims that go further than that are marked **[speculation]** inline.
Section §6 is entirely my own additions and is labelled as such throughout.

---

## 0. What counts as an axis

An axis is a map that sends mathematical concepts to mathematical concepts and theorems to
theorems. Reflecting a concept across an axis and finding no name on the other side is
either a gap in the library, a gap in the vocabulary of mathematics, or a proof that the
axis doesn't act there.

Three kinds turn up, and they behave very differently:

**(R) Reflections.** Involutions on a category: apply twice, get back where you started.
These have fixed points, generate ℤ/2 actions, and compose into product groups. Arrow
reversal and sign are the only two the studies actually contain.

**(G) Gradients.** Not involutions — one side is canonically "more" than the other, and the
map back needs choice, or a hypothesis, or doesn't exist. Data/Prop, total/partial,
global/local, structured/forgetful. These generate most of the actual duplication in
mathlib, and none of them has any mechanism.

**(P) Presentations.** Choices with no mathematical content that are nevertheless
observable inside Lean: stored-vs-derived, bundled-vs-unbundled, which of four equivalent
axioms is the field. These are the "meta-generators" the studies found. They are not axes
of mathematics; they are axes of *formalization*, and a crystal design's job is to make
them invisible rather than to symmetrize them.

The single most useful test I can offer for sorting a candidate axis:

> **Is it an automorphism of the category of models, or only of the notation?**

`to_dual` passes (order reversal really is an automorphism of the category of preorders).
`to_additive` fails — and mathlib proves it fails: `groupAddGroupEquivalence : GrpCat ≌
AddGrpCat` implemented as `obj X := AddGrpCat.of (Additive X)`
(`category-foundations.md` §1.5). The additive/multiplicative "duality" is the *identity*
functor wearing different notation. That single theorem is the sharpest thing in the eight
files, and it means one sixth of mathlib's `to_additive` infrastructure (16273 uses, 668
files) is mechanizing a symmetry that isn't one.

---

## 1. The op family: one axis, many slots

### 1.0 The claim

Order dual, categorical opposite, multiplicative opposite, complement, mono/anti,
limit/colimit, sub/quotient, injective/projective, mono/epi, image/coimage, left/right
adjoint, map/comap, yoneda/coyoneda, filter/ideal, upper/lower set, succ/pred, atom/coatom,
sSup/sInf, top/bot, pullback/pushout, kernel/cokernel, sheaf/cosheaf, left/right
cancellation, left/right ideals, `himp`/`sdiff`, `lfp`/`gfp`, Noetherian/Artinian,
`WellFoundedLT`/`GT`, `closure`/interior-operator, Galois insertion/coinsertion,
frame/coframe, Heyting/co-Heyting, and orientation reversal —

**are all one axis: reverse the arrows. They differ only in which category you're standing
in and which argument slot you apply it to.**

The studies contain the confirming identifications and note that mathlib doesn't use them:

- **order dual = op restricted to preorder-categories.** `CategoryTheory.orderDualEquivalence
  : Xᵒᵈ ≌ Xᵒᵖ` exists, is on the nose (`unitIso := Iso.refl _`), and is used **exactly three
  times in all of Mathlib** (`category-foundations.md` §2.1).
- **mul-opposite = op restricted to one-object categories.** `SingleObj M` has
  `comp x y := y * x`, and `SingleObj.mapHom : (M →* N) ≃ SingleObj M ⥤ SingleObj N` is
  proved (`category-foundations.md` §1.4). The bridge that would *say* this —
  `End (op X) ≃* (End X)ᵐᵒᵖ` — **is nowhere stated in the library** (§2.1).
- **complement = op on a Boolean algebra, trivialized.** `OrderIso.compl : α ≃o αᵒᵈ`
  (`order.md` §7). See §2 below.
- **mono/anti = op applied to one of two slots.** `to_dual`'s own header states the
  limitation with this exact example: `Monotone f` is self-dual if you dualise domain *and*
  codomain, dual to `Antitone f` if you dualise only one, and a constant can have only one
  registered dual (`order.md` §0, `category-foundations.md` §2.4).

### 1.1 The precise statement

For a statement mentioning categorical arguments $C_1,\dots,C_k$ (counting the ambient
category of the objects, and separately each variance slot of each construction), arrow
reversal generates $(\mathbb{Z}/2)^k$ acting on the statement. Not one ℤ/2 — $k$ of them.

- $k=1$: an ordinary self-contained duality. `sup`↔`inf`, `lim`↔`colim`, `mono`↔`epi`.
- $k=2$: `Monotone`, `Hom(-,-)`, `Adjunction`, any bifunctor. Four cells, mathlib names two
  and has a mechanism for one.
- $k=n$: an $n$-ary construction has $2^n$ variance patterns. Almost all are unnamed
  everywhere, not just in mathlib.

**Fixed points.** The fixed points of the op action are the self-dual notions, and they are
exactly where duality costs nothing: `IsDirected α r` (parametrised by the relation, so its
dual is a one-line `abbrev`), `Disjoint` (defined without reference to `⊓` specifically so
it dualises), `PFilter P := { dual : Ideal Pᵒᵈ }` (the filter theory *is* the ideal theory,
in one field), `LatticeHom`/`BoundedLatticeHom`/`CompleteLatticeHom` (`to_dual self`, the
whole content being an argument permutation — 528 such tags), `Bicone`/`IsBilimit` (the only
place in CategoryTheory where duality is built into a definition rather than applied after
it). `order.md` §1 and §12, `category-foundations.md` §2.3.

**Where it genuinely doesn't act.** Worth cataloguing as contrast cases, because they are
the ones a symmetric design must *not* try to fix:

- `FrameHom` — a frame is honestly not self-dual (`order.md` §7).
- `IsOpenQuotientMap` — open quotient maps are closed under `Prod.map`, general quotient
  maps aren't (`topology.md` §2). A real mathematical asymmetry.
- No Bochner monotone convergence theorem — a Banach space has no `⨆` (`measure.md` §5).
- `GroupWithZero` — the multiplicative absorbing element *is* the additive identity, so the
  "dual" would be trivial. Zero `to_additive` across 33 files (`algebra.md` §3.4).
- `ConditionallyCompleteLinearOrderBot` has no `...Top` — but that one *is* a gap, not a
  contrast case: it exists because `⊥` cooperated with the junk value and `⊤` didn't
  (`order.md` §11). Distinguishing these two shapes is the whole problem.

### 1.2 Four implementations, no bridges

`category-foundations.md` §2.1 tabulates this and it is the central mechanism finding:

| | what it is | double-dual defeq? |
|---|---|---|
| `Opposite α` | a one-field `structure` | **no** |
| `MulOpposite` / `AddOpposite` | `def … := PreOpposite α`, itself a structure | **no** |
| `OrderDual α` | `def OrderDual α := α`, bare synonym | **yes** |
| `@[to_dual]` | a metaprogram, no type-level dual at all | n/a |

The three type-level ones disagree in their implementation notes about whether the dual
should be opaque, and **none is defined in terms of another**. The measured cost of
`Opposite` not being a definitional involution: 293 `unop_op`/`op_unop` rewrites across 108
files, 387 uses of `Quiver.Hom.op_inj` as pure proof glue, 126 call sites routing through
the double-dual functors, plus a wall of coherence lemmas in `Opposites.lean` that "would
not exist if the opposite were a synonym."

So: **one mathematical axis, four unrelated implementations, one of which (`OrderDual`) gets
it right and is the only one whose transport lemmas are `rfl`.**

---

## 2. Self-duality witnesses: where the content actually is

A duality theorem is not the abstract op functor. It is a *specific identification*
$C^{op} \simeq D$. The op functor is free and says nothing; the identification is the
theorem.

mathlib's mechanism situation is exactly inverted with respect to this:

| witness | what it identifies | mathlib mechanism |
|---|---|---|
| `ᶜ` complement | $(\mathrm{Set}\,X)^{op} \simeq \mathrm{Set}\,X$ | **none** |
| `ᶜ` on opens/closeds | $\mathrm{Opens}^{op} \simeq \mathrm{Closeds}$ (Frame/Coframe) | none, but *bundling* buys it |
| `star` / conjugation | $A^{op} \simeq A$ for a ⋆-ring | none (structure only) |
| transpose | $\mathrm{Mat}^{op} \simeq \mathrm{Mat}$ | none |
| De Morgan | the signature automorphism realising complement | none |
| σ-algebra complement | σ-algebras are self-dual under `ᶜ` | **none**, and `measure.md` §1(d) notes it is exploited *tactically* (`MeasurableSet.iInter := .of_compl ∘ .iUnion`) and **never structurally** |

The complement case is the sharpest, because it's the one with the most measurable damage:

- `IsOpen` is a `def`, `IsClosed` is a `class` ("for technical reasons" — unstated), with
  **6** real instance sites in the whole library (`topology.md` §2).
- every closed lemma is the open one with `rw [← isOpen_compl_iff]` in front, hand-written,
  lemma by lemma.
- 241 distinct `isOpen_*` names, 240 `isClosed_*`, **79 stems present on both sides** out of
  ~400. One third twinned.
- `closure` gets 497 declarations, `interior` gets 152 — a 3.3× gap between two operations
  defined symmetrically two lines apart.
- `to_dual` exists and *refuses* this: `TopologicalSpace` and `Filter` both carry
  `@[to_dual_dont_translate]`. 207 `to_dual`-family uses under `Topology/`, **none** of which
  capture open↔closed.

**The structural reason it has no mechanism** — and this is my analysis, not the files':
`to_dual` is a *name rewriter*. It can automate a duality exactly when the duality is a
permutation of the signature's symbols (`sup`↔`inf`, `top`↔`bot`). Complement is not a
signature permutation; it's a semantic involution that fixes the signature and moves the
elements. No amount of name rewriting reaches it. Same for `star`, transpose, and
Pontryagin. **[speculation]** — but it predicts the coverage data correctly, including
which files have zero tags.

**Consequence for the crystal goal:** the mechanisable half of duality (name permutation)
is the half with no mathematical content. The half with content (the witnesses) is
un-mechanisable by that technique and has zero coverage in mathlib.

---

## 3. Sign: the second reflection

$x \mapsto -x$ on an abelian object, $x \mapsto x^{-1}$ multiplicatively. Independent of op:
it's an automorphism of the additive group, unchanged in $R^{\mathrm{mop}}$, and it is not
a ring map at all.

- **Acts on:** any object with a group structure. Any object with an involution, really.
- **Fixes:** the 2-torsion. If 2 is invertible, the object splits into ±1 eigenspaces.
- **Involution:** yes, always, definitionally.
- **Generates:** even/odd, `posPart`/`negPart`, `oneLePart`/`leOnePart`, `IsSquare`/`Even`,
  `EReal`'s sign, `recENNReal`'s ±(an `ℝ≥0∞`) view, `abs`/`mabs`, orientation of an interval.

Evidence that mathlib has this axis without naming it: `mabs`, `oneLePart`/`leOnePart` and
`IsSquare` were **invented as multiplicative preimages** so that `abs`, `posPart`/`negPart`
and `Even` could be their `to_additive` images (`algebra.md` §3.5). That is the machinery
*generating* ad-hoc structure — an axis being faked by notation because the real one
(a ℤ/2-grading) isn't available.

**General fact worth making explicit in the catalogue:** every involution on a linear object
where 2 is invertible produces a ℤ/2-grading. So **each reflective axis in §1 and §3, applied
to a linear object, automatically generates an even/odd decomposition.** mathlib has this
nowhere as a general mechanism, only as one-off instances (`Even`, `posPart`,
`EReal.recENNReal` with a `proof_wanted` still open — `tower-and-numbers.md` §B.7).

---

## 4. Signature relabeling: the fake axis, and the test

`Additive`/`Multiplicative` and `to_additive` are an automorphism of *notation*. The
diagnostic evidence, all from `algebra.md` §3:

- `to_additive` sets `isDual := false`; `to_dual` sets it true, and `Core.lean:296` acts on
  the flag — *if dual, also insert the reverse translation*. **The code contains the
  admission that mul/add is not an involution.**
- It's a *chain*, not a ℤ/2: `pow → NSMul`, so `Pow ↦ SMul ↦ VAdd`, with 62 sites applying
  the attribute twice to get three lemmas from one. A partial order, not a symmetry.
- It cannot generate structures at all, so **every class in the algebraic hierarchy is typed
  out twice by hand**; the file that *defines* the duality
  (`Algebra/Group/TypeTags/Basic.lean`) has 60 instances and zero `to_additive`.
- The name map runs through *English*: `nameDict` (44 entries) then `abbreviationDict` (48
  entries) which exists because the first is wrong. `zeroLE→Nonneg`, `ltzero→Neg`.
- And it has produced multiplicative concepts whose only purpose is to be preimages (§3
  above), one of which mathlib's own docstring says of: **"Examples seem rare."**

This is worth keeping in the catalogue not as an axis but as the **canonical false
positive**, and as the source of the test in §0. A candidate axis that is only a relabeling
will look exactly like a real one at the name level and will fail the model-category test.

**The real axis in this neighbourhood** (mine, see §6): not add-vs-mul, but the interaction
of *two* monoidal structures on one object (a rig: `⊕` and `⊗`, cartesian and cocartesian).
That's why `OrderedDiv` does not and should not exist while `OrderedSub` does
(`algebra.md` §2), and why "the moment `+` and `*` share a type, the framing collapses"
(`Algebra/Order/Ring/` has exactly one `to_additive`, and it's a failure case).

---

## 5. Gradients: the non-involutive generators

These are where most of the duplication in the eight studies actually comes from. None is a
symmetry; each is a *direction*, and the reflect-and-find-gap move for them is "given one
side, is the other named, and what does the map between them cost?"

### 5.1 Truncation — data ↔ Prop

One direction free, the other needs choice.

| data | Prop | bridge |
|---|---|---|
| `Fintype` | `Finite` | `Fintype.ofFinite`, noncomputable, deliberately not an instance |
| `Inhabited` | `Nonempty` | 3 bridges with 1 body; 830 vs 157 instances |
| `Encodable` | `Countable` | `Encodable.nonempty_encodable` |
| `Equiv` | `Bijective` | `Equiv.ofBijective`, noncomputable, **re-crossed 12 separate times** |
| `Mˣ` | `IsUnit` | bridged *twice*, one noncomputable, one computable off junk `⁻¹` |
| `Iso` | `IsIso` | `asIso` noncomputable — same pair as the row above, no formal link |
| `Opens` | `IsOpen` + `Set` | full `coe_*` translation layer |
| `Finset` | `Set.Finite` | `Set.Finite.toFinset`, noncomputable |
| `WellFoundedRelation` | `IsWellFounded` | three separate routes in |
| `Unique` | `ExistsUnique` | the inversion: data that's provably a Prop |

`Finite`/`Fintype` and `Iso`/`IsIso` vs `Mˣ`/`IsUnit` are the two rows worth staring at.
The first is the **one place the duplication is earned** — `Finite` works on `Sort*` and
`Fintype` doesn't, a genuine universe constraint (`collections.md` §4.2). The second shows
the same pair implemented twice in two languages with **no formal link at all**
(`category-foundations.md` §4.8).

Mechanism: **none.** The split is held apart by a prose style rule in a module docstring
("Theorems should use `Finite` instead of `Fintype`, unless…"), `collections.md` §4.3.

The sharpest single foundational item, from `category-foundations.md` §3.5: Lean has **no
definite description operator separate from `Classical.choice`**, so `ExistsUnique` extracts
its witness via `Exists.choose` and provable uniqueness buys nothing computationally.

### 5.2 Totalization — partial ↔ total, and which junk

Every partial operation forced total picks a junk value, and the junk becomes a convention
that propagates into statements.

Inventory across the studies: `0⁻¹ = 0` (an *axiom of the class*, `GroupWithZero`),
`x/0 = 0`, `x % 0 = x`, truncated `Nat` subtraction (~765-1105 lines, 72 `tsub_*` names,
plus `AddLECancellable`'s 49), **four** `Int` division conventions in core with ~500
mirrored lemmas, `sSup ∅` pinned in three stages and **on the sup side only** (junk value
appearing in the *conclusion* of `cbiSup_eq_of_not_forall`), `Nat.card = 0` on infinite
input, `∞ - ∞ = 0`, `0 * ∞ = 0`, `fderivWithin`'s three-branch `dite` with a hand-inserted
"prefer 0" tiebreak, `Filter.lim` via `Classical.epsilon`, `∫ f = 0` when not integrable
*and* when the codomain isn't complete, `toMeasurable`'s three nested `dite`s over three
`Exists.choose`s sealed behind `irreducible_def`.

Two entries deserve to be lifted out:

- **Two incompatible subtractions on `WithTop`**, kept apart only because one is registered
  for `AddCommGroup α` which has no bottom element (`tower-and-numbers.md` §B.4). "The same
  construction carries two contradictory conventions, kept apart by a typeclass accident
  rather than by design."
- **`0 * ∞ = 0` is the one convention in the whole corpus justified by an external
  mathematical constraint** — measure theory — and `EReal`'s `⊥ + ⊤ = ⊥` is then derived
  from it via wanting `exp`/`log` to be homomorphisms. A real dependency chain, not
  arbitrariness (`tower-and-numbers.md` §B.3). A crystal design has to honour it.

And the positive pattern, from `measure.md` §4: `AEMeasurable.mk` is a bare
`Classical.choose` that **costs nothing**, because the choice is discharged into a quotient
(`AEEqFun`) before any statement is made about it. No uniqueness lemma is needed and none
exists. *Undetermined choices are fine exactly when a quotient eats them.*

Mechanism: **none.** The reflect move here is not "find the dual" but "find the refinement":
for each junk convention, name the partial operation it totalizes and the alternative junk.
`WithTop`, `Option`, subtypes and dependent arguments are the four refinements the studies
mention (`order.md` §17).

### 5.3 Presentation — stored ↔ derived

Formalization-only. mathlib proves its own fields redundant in `Algebra/Group/Ext.lean`:
`Group.ext` takes **only** `h_mul` and derives `one`, `inv`, `div`, `zpow`, `npow`.

Inventory: `npow`/`nsmul`/`zpow`/`div`, every cast field (`natCast`, `intCast`, `ratCast`,
`nnratCast`, `qsmul`, `nnqsmul` — four of them in the definition of `Field`),
`Algebra.smul_def'`, `Preorder.lt`, `LinearOrder`'s five redundant data fields and three
coherence proofs, `CompleteLattice`'s six, `LocallyFiniteOrder`'s four intervals,
`GaloisInsertion.choice`, `ClosureOperator.IsClosed`, the topology inside `UniformSpace`,
the uniformity + bornology + `edist` inside `PseudoMetricSpace`, the norm inside
`InnerProductSpace`, `Finsupp.support`.

The rule generating all of it is stated by mathlib itself: **Prop fields are free, data
fields are not** (`library_note «forgetful inheritance»`, `algebra.md` §0).

This is not an axis of mathematics and should not be symmetrized. It is the thing a crystal
design is trying to make unobservable. Listed here because it is responsible for the
*majority* of what the eight files found, and because it masquerades as an axis: every
"should this be a field or derived?" looks like a two-sided choice and is not one.

### 5.4 Locality — global ↔ along a filter / site / germ

Not a ℤ/2; a family indexed by the filter. This is what generates the continuity and
differentiability explosions.

`ContinuousAt` / `ContinuousWithinAt` / `ContinuousOn` / `Continuous` — and
`continuity-and-limits.md` §1 finds the reason the four exist, stated in source:
**dot-notation namespacing**, not mathematics (`ContinuousWithinAt.tendsto`'s docstring says
the wrapper exists "so that `ContinuousWithinAt.comp` will have a different meaning" than
`Filter.Tendsto.comp`). Cost: ~170 statements written out four times, ~165 more two or
three times, and the semicontinuity and equicontinuity hierarchies replicate the same split
*inside themselves*.

The same file contains the control experiment: `𝓝[≠]`, `𝓝[≥]`, `𝓝[≤]`, `𝓝[>]`, `𝓝[<]` are
**pure notation**, no new definitions, no lemma families. The entire one-sided-limit zoo
costs five notation lines. So: **the filter language eliminates the direction axis
completely and the locality axis not at all, and the difference is that one got names.**

Derivatives multiply it by two more axes (codomain dimension, ambient manifold): 18
declarations for "the derivative of a sum".

Mechanism: **none.** And a structurally identical case in measure theory: there is **no
attribute generating the a.e. version from the non-a.e. version** and none generating the
strong version from the plain one — the entire cross-variant axis is hand-written, ~6
predicates × ~90 lemmas (`measure.md` §4).

### 5.5 Forgetting — the structure filtration

`List ↠ Multiset ↠ Finset`, `MetricSpace ↠ UniformSpace ↠ TopologicalSpace`,
`TopologicalSpace ⇝ MeasurableSpace` (via `borel`). Each forgetful functor has a potential
left adjoint (free) and right adjoint (cofree), and mathlib names the left one sometimes and
the right one essentially never.

Two of these carry the study's sharpest findings:

- **`borel` loses almost all information and doesn't preserve products.** Any two uncountable
  standard Borel spaces are Borel isomorphic. So measure theory *has* to be bolted on; the
  bill is 1071 `BorelSpace`/`OpensMeasurableSpace` hypothesis slots, a `borelize` tactic that
  is a manual Prop→defeq converter, `SecondCountableTopologyEither` (a typeclass whose
  content is a **disjunction**, wrapped so TC resolution can find it from either side), and
  17 `Measurable*` classes shadowing the `Continuous*` ones with an extra ₁/₂ split topology
  doesn't need (`measure.md` §0, §2).
- **the container tower collapses two orthogonal axes into one chain** (`collections.md` §0):
  "remembers order / multiplicity / neither" and "is data / is a predicate" are independent
  questions, and `List → Multiset → Finset → Set` mixes them. Measured: 408 shared lemma
  names between `Finset` and `Set`, 204 `Finset`/`Multiset`, 15 duplicated *filenames*.

### 5.6 Separation — pseudo ↔ separated

The Kolmogorov quotient axis. `PseudoMetricSpace`/`MetricSpace`,
`PseudoEMetricSpace`/`EMetricSpace`, `Seminormed*`/`Normed*`, `Preorder`/`PartialOrder`,
`eLpNorm` seminorm / `Lp` norm.

`tower-and-numbers.md` §A.6 finds mathlib using **three different mechanisms for this one
distinction at three heights of the same tower**: class duplication in the metric layer,
class duplication in the normed layer, an instance parameter (`[SeminormedAddCommGroup E]`
vs `[NormedAddCommGroup E]`) at the inner-product layer, and class duplication again on
`InnerProductSpace.Core`. Two idioms for one distinction, coexisting.

### 5.7 Adjoint completion

Not an axis but the most productive *move*: given a functor, name its adjoints. Worked in
§9 below.

---

## 6. Axes I'd expect from mathematics that the eight files don't mention

**Everything in this section is my own addition.** None of it is a finding from the studies;
each is a candidate axis I'd expect a complete catalogue to carry, with a note on where (if
anywhere) the studies brush against it.

**6.1 Self-duality witnesses as a first-class category.** §2 above. The studies find
complement, star is unmentioned, transpose is unmentioned. I'd expect the catalogue's real
content to live here: Stone (Boolean algebras ↔ Stone spaces), Pontryagin (LCA groups,
self-dual, exchanging compact and discrete), Gelfand (C\*-algebras ↔ compact Hausdorff),
Galois (field extensions ↔ subgroups), Grothendieck/affine (rings ↔ affine schemes), Tannaka
(groups ↔ their representation categories), Lawvere (theories ↔ algebras), matroid duality,
planar graph duality, Legendre/Fenchel transform (convex functions, an involution), Fourier
(a self-duality of $L^2$ exchanging position and momentum, smoothness and decay). Each is a
*specific identification* $C^{op} \simeq D$ and each induces a reflection on every concept
in $C$. Pontryagin in particular makes **compact/discrete and finite/infinite into genuine
reflections**, which they otherwise are not.

**6.2 Syntax / semantics.** Theory ↔ category of models, Free ⊣ Forget, Lindenbaum–Tarski,
proof ↔ program, term ↔ value. The general shape containing 6.1: a duality between a
presentation category and a semantic category. Directly relevant here, since `motif` itself
is Rust-types-as-signatures compiling to egglog-as-semantics. mathlib touches this only in
an isolated `ModelTheory/` subtree and in the `Free*` constructions.

**6.3 Variance as a per-slot attribute.** §1.1 above. The general statement — an $n$-ary
construction has $2^n$ variance patterns — is not in the files; they contain only the $n=2$
instance (`Monotone`/`Antitone`) and only as a limitation of `to_dual`. I'd expect a clean
catalogue to index the op-axis by slot from the start rather than discovering the problem at
$n=2$.

**6.4 Orientation / time reversal.** Path reversal, opposite path category, quiver reversal,
$\int_a^b = -\int_b^a$, reversal of a filtration, forward/backward stochastic processes, the
arrow of time in a directed graph. `measure.md` §5 contains a beautiful instance without
naming the axis: `intervalIntegral` is *defined* as a signed difference specifically to avoid
an `if`, and "the `if` the header proudly avoided in the definition reappears as a lemma"
(`intervalIntegral_eq_integral_uIoc = (if a ≤ b then 1 else -1) • ∫ x in Ι a b`). The file
calls this **conserved asymmetry** — the orientation must be paid for somewhere, and the only
choice is where. That phrase deserves to be a catalogue-level concept.

**6.5 The Koszul sign rule / braiding.** Where op and sign (§1, §3) fail to commute:
$(a \otimes b)(c \otimes d) = \pm(ac \otimes bd)$. Any graded setting where transposition
introduces a sign. The composition relation between the two reflective axes. Absent from the
files; absent from mathlib as a general mechanism.

**6.6 Discrete / continuous, and finite / infinite.** Not symmetries on their own — they
become reflections only under a specific duality (Pontryagin, Stone) or an analogy
(sum/integral, difference/derivative, `SuccOrder`/`IsSuccArchimedean` vs the reals). The
files note `SuccOrder`-only files and a TODO to generalize the ℕ/ℤ monotonicity block to
succ orders (`order.md` §16), which is exactly the discrete half wishing for the axis.

**6.7 Extension / restriction, and the triple adjunction.** Kan extensions (Lan ⊣ res ⊣ Ran),
induced ⊣ restriction ⊣ coinduced representations, extension of scalars ⊣ restriction ⊣
coinduction, $\exists \dashv f^* \dashv \forall$. The **three**-term pattern, not two. The
studies only ever look for *the* dual, never for the third term. §9 works this.

**6.8 Suspension / loops, shift, dimension.** $\Sigma \dashv \Omega$, degree shift in a
graded object, Bott periodicity. Entirely absent.

**6.9 Archimedean / ultrametric.** `tower-and-numbers.md` §A.5 finds
`NonarchAddGroupSeminorm` with **no multiplicative counterpart at all** — the ultrametric
side of the theory exists only additively. I'd expect archimedean/non-archimedean to be a
catalogue axis in its own right (the two completions of ℚ, two shapes of valuation theory),
not a leak in a `to_additive` table.

**6.10 Cartesian / cocartesian monoidal structure.** §4 above: the real axis near
add-vs-mul. Product vs coproduct as monoidal structures, and a rig as the interaction of
two. Predicts that `OrderedSub` should exist and `OrderedDiv` should not — which is exactly
what mathlib found empirically and recorded as a comment (`algebra.md` §3.4).

---

## 7. Mechanism inventory

Which axes mathlib can move along automatically, and which it cannot.

| axis | mechanism | measured coverage |
|---|---|---|
| order dual | `OrderDual` (defeq involution) + `@[to_dual]` | 2703 tags; **85 of 312** files in `Order/`; `Atoms.lean` 0 tags in 1315 lines |
| categorical op | `Opposite` (structure, **not** defeq) + `@[to_dual]` toehold | 466 tags, **24 of 1089** files; `Limits/Opposites.lean` 616 lines, 0 tags |
| mul / add | `Additive`/`Multiplicative` + `@[to_additive]` | 16273 tags, 668 files — **but zero structures generated** |
| mul-opposite | `MulOpposite`/`AddOpposite` types only | no translation attribute at all |
| complement | **none** | 79 of ~400 twinned stems in `Topology/`; `closure` 497 vs `interior` 152 |
| variance (mono/anti) | **none — structurally blocked** | "a constant can have only one dual" |
| sub / quotient | **none** | `Subobject` exists, quotient-object doesn't; `WellPowered` has no `WellCopowered` |
| limit / colimit | op + hand-writing | `HasLimits.lean` 1308 lines split down the middle; `IsLimit.op` and `IsColimit.op` have **identical 11-line proofs typed twice** |
| injective / projective | bridge exists | `injective_iff_projective_op` used **exactly once**, three lines after it's stated |
| data / Prop | **none** — a prose style rule | 830 `Inhabited` vs 157 `Nonempty` instances |
| total / junk | **none** | ~80 `toFinite_tac` sites, ~469 `UniqueDiff*` occurrences, 48 `≠ ∞` in `Lebesgue/` |
| stored / derived | **none** (it is the generator) | 5591 `backward.isDefEq.respectTransparency false` across 1539 files |
| star / transpose | none (structure only) | — |
| local / global | **none** | ~170 continuity statements ×4 |
| a.e. / everywhere | **none** — flagged as the largest mechanisable win | ~6 predicates × ~90 lemmas |
| dist / edist / nndist | **none** | 72 + 76 shared stems, 42 across all three |
| semi / full | three different mechanisms in one tower | — |
| σ-algebra self-duality | **none**, though `to_dual` machinery is in the library | exploited tactically, never structurally |

**The pattern:** mathlib has a mechanism for exactly the axes that are *permutations of the
signature's symbols*, and no mechanism for any axis that isn't. `sup`↔`inf` and
`one`↔`zero` are name swaps; complement, star, mono/anti, a.e., local/global and data/Prop
are not, and all six have nothing.

Two kinds of failure worth separating, because they need different fixes:

- **Structural failures of name-rewriting**: multiple dual slots (mono/anti), structures and
  classes (the tool "translates theorems and defs but not inductive types and structures" —
  so **every dual class in the library is typed out twice by hand**), metacode and
  delaborators (26 lines duplicated character for character for `⨆`/`⨅`), docstrings
  (`to_dual` doesn't carry them, so generated declarations inherit *wrong prose* — three
  confirmed instances in `order.md` §10 and §15).
- **Contingent failures**: names that aren't dual (`himp`/`sdiff`, `compl`/`hnot`,
  `symmDiff`/`bihimp`, `glb`/`LUB`, `lfp`/`gfp`, `epigraph`/`hypograph`), and files nobody
  got to. `Heyting/Basic.lean` is 193 lemmas / 4 tags purely because of the first.

---

## 8. Composition structure, and the count

### 8.1 The group

For a single statement, the reflective axes generate

$$(\mathbb{Z}/2)^{k} \;\times\; (\mathbb{Z}/2)^{s} \;\rtimes\; \mathrm{Aut}(\Sigma)$$

where $k$ = number of categorical slots (op, one per slot), $s$ = number of linear objects
carrying an involution (sign), and $\mathrm{Aut}(\Sigma)$ = the automorphism group of the
signature. The semidirect product because a signature automorphism can permute the slots.

The important structural fact is that **$\mathrm{Aut}(\Sigma)$ and the op action overlap,
and the overlap is exactly the mechanisable part.** For a lattice, the signature
automorphism `sup`↔`inf`, `top`↔`bot` *is* the order dual — so `to_dual` covers lattices
well. For a Boolean algebra, complement is an op-witness that is *not* in
$\mathrm{Aut}(\Sigma)$ — so `to_dual` covers it not at all. For a group, $\mathrm{Aut}(\Sigma)$
is trivial (`to_additive` is the identity in disguise) while op is real and unmechanised.
**[speculation]** — this is my model, and the evidence for it is that it predicts the
coverage table in §7, including the zeros.

### 8.2 How the axes relate

- **Same axis, different corner:** order dual, categorical op, mul-opposite, complement,
  mono/anti, limit/colimit, sub/quotient, injective/projective, adjoint-flip, map/comap,
  filter/ideal, succ/pred, atom/coatom, Noetherian/Artinian. All §1. mathlib implements
  these as **four unrelated mechanisms with no bridges**, and the one real bridge that
  exists (`orderDualEquivalence`) is used three times.
- **Independent, generating a product:** op and sign commute (except for the Koszul sign,
  §6.5). Both are independent of every gradient in §5.
- **Only makes sense inside another:** complement requires a Boolean structure; on a Heyting
  algebra it *degenerates into two half-complements* (`compl` underestimates, `hnot`
  overestimates — mathlib documents them as dual and gives them names sharing nothing,
  `order.md` §4). Sign requires a group. The a.e. axis requires a measure. Locality requires
  a filter. So the catalogue is not flat: several axes are **conditional on a structure
  being present**, and their degeneration when it isn't is itself informative.
- **Gradients don't compose into a group at all** — they compose into a lattice of
  refinements. data/Prop × total/partial × local/global × semi/full is a 4-cube of
  *presentations* of one concept, and mathlib populates it unevenly per corner of the
  library (six measurability predicates, four continuity predicates, five integral
  surfaces, three cardinality families).

### 8.3 The count

Honest answer to "how many independent axes":

**Two reflective generators.**
1. Arrow reversal (op), slot-indexed — generating $(\mathbb{Z}/2)^k$ per statement.
2. Sign / inversion, generating $\mathbb{Z}/2$ per linear object.

Everything the eight files called a duality is one of these two, or a witness for one of
them, or a signature relabeling that only looks like one.

**Seven generative (non-involutive) axes**, which is where the actual duplication is:
3. Truncation (data ↔ Prop)
4. Totalization (partial ↔ total, with a junk choice)
5. Locality (global ↔ along a filter / site / germ)
6. Forgetting (the structure filtration, with free ⊣ forget ⊣ cofree)
7. Separation (pseudo ↔ separated)
8. Adjoint completion (given a functor, name its adjoints — §9)
9. Presentation (stored ↔ derived) — **formalization-only, not an axis of mathematics**

**Plus one family that is not an axis but the content of all of them:** the self-duality
witnesses (§2, §6.1) — complement, star, transpose, Stone, Pontryagin, Gelfand, Galois,
Fourier, Legendre. These are what make the op axis *bite*; without an identification
$C^{op} \simeq D$, op is a free and empty operation. mathlib has a mechanism for the empty
operation and none for any of the witnesses.

So: **2 + 7, with the ninth not really belonging and the interesting one (witnesses) not
being an axis at all.** If the crystal target is "nothing undetermined, everything
symmetric", the catalogue says the leverage is in the witnesses and the gradients, not in
adding more `to_dual`.

---

## 9. Worked example: reflect the image functor

Small, self-contained, and it produces gaps of both kinds (missing from mathlib, missing
from mathematics).

### The concept

`Set.image f : Set α → Set β`. In mathlib: `{f a | a ∈ s}`, `Data/Set/Defs.lean:261`.

### The axis: adjoint completion (§5.7)

`Set.image f ⊣ Set.preimage f ⊣ Set.kernImage f` — the standard $\exists_f \dashv f^*
\dashv \forall_f$ triple. All three exist in mathlib
(`Data/Set/Operations.lean:124, 148`).

### Reflect and count

From `collections.md` §5.5:

| | lemmas repo-wide |
|---|---|
| `image` | ~4162 |
| `preimage` | ~1544 |
| `kernImage` | **14** |

The right adjoint is named and has **no API**. The study is already precise about what
*isn't* the cause: both `Set.mem_image` and `Set.mem_preimage` are `Iff.rfl`, so the
asymmetry is not in the proofs — it's in the *shape of the definition*: preimage is a
substitution, image is an existential, `kernImage` is a bounded universal. Logically the
existential and universal quantifiers are symmetric. The library has 4162 lemmas about ∃
and 14 about ∀.

**Gap 1 (missing from mathlib, clearly):** the `∀`-along-`f` half of the quantifier
adjunction is unpopulated. It is not missing from mathematics — it's Lawvere's $\forall_f$,
and it's the reason `Set.preimage` has a right adjoint at all.

### Now reflect *the same triple* along a second axis: the container filtration (§5.5)

| container | left adjoint (image) | middle (preimage) | right adjoint |
|---|---|---|---|
| `Set` | `Set.image`, ~4162 | `Set.preimage`, ~1544 | `Set.kernImage`, 14 |
| `Finset` | `Finset.image` *and* `Finset.map` — two of them | `Finset.preimage`, **noncomputable, needs `Set.InjOn`** | **nothing** |
| `Multiset` | `Multiset.map` | — | — |
| topology | `coinduced` | `induced` | **nothing** |
| σ-algebra | `MeasurableSpace.map` | `MeasurableSpace.comap` | **nothing** |
| subobjects | `map` | `comap` | **nothing** |

Two findings fall straight out, both already in the studies but not connected:

- **Gap 2 (missing everywhere, including mathematics as mathlib practises it):** the right
  adjoint of `comap`/`induced` has no name in *any* row but the first. `topology.md` §1 and
  `measure.md` §1(b) independently observe that `map`/`comap` and `coinduced`/`induced` are
  the same adjunction proved twice under two names — and neither notices that the triple is
  truncated to a pair in both.
- **Gap 3 (the difficulty moves):** on `Set`, image is the hard direction and preimage is
  free. On `Finset`, it inverts — `Finset.preimage` is noncomputable with an injectivity
  side condition. `collections.md` §5.5 calls this "a strong sign the container and the
  operation are entangled when they should be orthogonal." Reflecting across the container
  axis and finding the *difficulty* isn't invariant is itself the signal.

### Cross-check against §5.2 (totalization)

Why is `Finset.preimage` hard? Because the preimage of a finite set need not be finite. So
the container axis and the totalization axis interact here: `Finset` is `Set` + a finiteness
gradient, and `preimage` doesn't preserve it. The refinement (not the junk value) is what
mathlib chose — an `InjOn` hypothesis — which is the *right* move by §5.2's standard and is
the exception rather than the rule in the corpus.

### Two more gaps, one line each

- **`coborder` is defined and `border` is not.** `topology.md` §2: `coborder s :=
  (closure s \ s)ᶜ` exists, and its docstring admits **the name is mathlib's own because
  the notion is unnamed in the literature**, derived from the Hausdorff `border s :=
  s \ interior s` — *which mathlib does not define*. So the complement of a thing exists as
  a definition while the thing itself does not, and the *literature* has the gap too. This
  is the cleanest small instance of "missing from math itself" in the eight files.
- **The container cube has 8 corners and 4 names.** Axes: remembers-order × remembers-
  multiplicity × data-or-predicate (`collections.md` §0 identifies the first two as
  collapsed into one chain). `List`, `Multiset`, `Finset`/`Set` name four cells. Unnamed:
  the predicate versions of `List` and `Multiset`, and — reflecting `Multiset` across the
  finite/infinite gradient — "a multiset that may be infinite", i.e. `α → ℕ∞`. That object
  is used constantly in practice (divisor counting, multiplicity of roots and primes) and
  has no name in mathlib and, as far as I know, no standard name in mathematics.
  **[speculation]** on the "no standard name" part — I did not check the literature.

### What the move looks like, abstracted

1. Pick a concept and its defining data.
2. For each reflective axis (§1, §3): apply it, ask if the image has a name, and if it
   doesn't, ask whether that's because the axis doesn't act (contrast case) or because
   nobody wrote it (gap).
3. For each gradient (§5): ask what's on the other side and what the map costs.
4. **Then reflect the whole row along a second axis** and look for the cell counts to be
   uneven. That's where the mathlib-specific gaps are — the corpus is evidence about which
   corners people needed, not about which corners exist.
5. Anywhere the *difficulty* isn't invariant under an axis, two things are entangled that
   should be orthogonal.

---

## 10. Open questions for the next pass

- **Is the signature-automorphism / model-automorphism split (§0, §8.1) actually the right
  criterion?** It predicts the §7 coverage table and separates `to_dual` from `to_additive`
  correctly, but it is my model and nothing in the eight files states it.
- **Where do the witnesses (§2, §6.1) go in the catalogue?** They are not axes, but they're
  where the theorems are. A catalogue that lists only axes lists only the empty half.
- **Does the gradient lattice have a normal form?** data/Prop × total/partial ×
  local/global × semi/full × stored/derived is a 5-cube, and every corner of mathlib
  populates it differently. Whether that's one structure or five unrelated ones is unsettled.
- **Which axes are conditional on which structures?** §8.2 sketches this; a real catalogue
  needs it as a dependency graph, including the degenerations (complement splitting into
  `compl`/`hnot` on a Heyting algebra is the model case).
- **Nothing here was checked against a source outside mathlib.** Every claim about what
  mathematics generally does — §6 in particular — is mine and unverified.
