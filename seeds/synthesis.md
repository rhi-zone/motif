# synthesis: attack on the six seeds

Inputs: the six files in this directory plus `mathlib-study/axes.md`. Everything here is my
reading of those files; where I say a seed is wrong I quote it. Tags:

- **[checked]** I verified it during this pass (repo source, or a short argument written out here)
- **[std]** standard theorem, not re-proved
- **[from memory]** literature I believe but did not open
- **[spec]** my own construction, unverified

The mathlib checkout the seeds cite (`langlands/.lake/packages/mathlib`) is not present in
this ecosystem checkout, so none of their file counts were re-run. Their mathlib claims are
taken as reported.

---

## 0. verdict, up front

1. **The shared root is real, but for the shape only.** All six roots are `Hom : A → B → V`
   with a value object `V` and one bolt-on. What the shape cannot produce is `ℕ`. Three seeds
   import it honestly (analysis, geometry root B, number theory); three derive it via a free
   construction that only exists if an infinity axiom is already present. "Nothing ad hoc"
   already fails once, at the natural numbers object, and that is a fixed cost, not a risk.
2. **The 13 new move kinds collapse to 3 genuinely new ones** (idempotent adjunction under
   four names, dualizing-object witness, compound), plus one thing that is not a move at all
   (change of base, which is a functor *between* grids) and a pile of theorem shapes and
   defect records that were mislabeled as moves. Foundations' "every move is an adjunction,
   kind = what the monad does" survives for single-cell moves, reclassifies most of algebra's
   and order's axiom ladders as modalities rather than translations, and misses compounds and
   base change.
3. **The crystal analogy is decorative as "crystal" and load-bearing as two sub-metaphors:**
   the point group (op + witnesses), and inflation (scaling reproduces the pattern at a larger
   scale, never exactly, with defects in fixed positions). There are almost no translation
   groups anywhere; "quasicrystal" was used for three different phenomena; polymorphs kill
   "one crystal". The honest word is *substitution system*, not lattice.
4. **Most of the "contradictions" are naming collisions**, resolvable from the files
   themselves. Two are real forks: whether change-of-base is a move or a coordinate change,
   and whether the coordinate system (which is ℕ-valued everywhere) sits inside the grid.
5. **Zero pre-registered predictions exist.** Every "empty cell, later filled" in the six
   was retrofitted. Every headline empty cell with content is a famous open problem the grid
   re-derived. The OEIS protocol is real but applies only where the grid is already densest.
6. **Kill-shot assumption: that a concept has a unique address.** Five of the six headline
   empty cells relocate to an occupied cell under a change of coordinates, and the six files
   contain the counterexamples themselves.

---

## 1. the shared-root claim

### 1.1 what each seed actually said

| seed | root as stated | root as `Hom : A → B → V` + bolt-on |
|---|---|---|
| foundations | `Γ ⊢ A` with id + cut; "I claim identity, not analogy" (§1.1) | arrow, `V = Prop`, bolt-on: the root applies to itself (S1) |
| algebra | monoid (seed magma, meta-root equational theory) | one-object arrow, `V = Set`; bolt-on: equations |
| category | `Hom : V → V → Sort` with coordinates (codomain, slot count) | arrow, literally |
| geometry A | presheaf on probes `T`, localize `W` | `Hom(P, X)`, `A = T`, bolt-on: a localization |
| geometry B | lax `(𝕋, 𝒱)`-algebra | arrow, `V = 𝒱` a quantale, domain twisted by a monad |
| analysis | `limit ⊗ ℕ`, presented as `(T, V)`-lax algebra | **identical to geometry B**, same book cited (Hofmann-Seal-Tholen) |
| number theory | initial object of a doctrine, evaluated at `CRing` = `ℤ` | **not an arrow shape**: a particular object (`Free(∅)`) in a particular cell |

So it is not "4 of 6 say arrow". It is: five describe the *shape* arrow-with-value-object and
they agree on the codomain coordinate being the main parameter (category §1.1 names it; geometry
B and analysis vary it; foundations fixes it at Prop; algebra fixes it at Set). Analysis and
geometry B are the same root, found independently, from the same book. That is the one
non-trivial convergence, and it is not a convergence on the word "arrow", it is a convergence
on a specific published two-parameter grid.

Number theory is the outlier and the seed is honest about it (§0.3: "ℤ is not the root, 'the
initial object' is"). But "initial object of `CRing`" presupposes the cell `CRing`, i.e. the
whole algebra shell up to two operations plus distributivity. Its root is a *cell of algebra*,
not a root. The Lubin-Tate "triple point" (§0.3) is evidence that regions share cells, which
is a different claim from sharing a root, and it is equally evidence for §7 below (addresses
are not unique).

### 1.2 is the collapse real or fashionable?

Test: does the identification predict anything, or only relabel? Three places where it
predicts:

- Category §1.3 and algebra §2.3 S2 produce the *same ladder term by term* (set/quiver,
  magma/CategoryStruct, semigroup/semicategory, monoid/category, group/groupoid), and
  analysis §4 S1 independently says the lax-algebra axioms are the monad unit/multiplication
  laws, i.e. the same two axioms. Three seeds, three vocabularies, one two-rung ladder. That
  is not a relabel; it is a checkable alignment and it checks.
- Foundations §2.7, category §5.2 (Baez-Dolan grading), algebra §2.2 (T1 vs T2) are the
  same trichotomy: add property = idempotent monad = fully faithful forgetful; add
  structure/stuff = free monad = faithful / neither. Nobody noticed they had converged. See §3.3.
- Geometry §1.4 root B = category S3 change of enrichment at `V = quantale` plus a monad. So
  geometry's "two roots" are "arrow" and "arrow with `V` non-boolean". Which brings in:

### 1.3 where numbers come from

Geometry §1.4: "nothing in root A produces a *number* (distance, curvature, volume, Hausdorff
dimension) without importing a line object". Analysis §0: "the honest seed is `limit ⊗ ℕ`",
and §1.3: `[0,∞]` is `ℕ` localized, completed, topped. Number theory: root is `ℤ` = group
completion of `ℕ`. Three seeds put `ℕ` at the root as an import.

The other three claim to derive it:

- algebra §1.3: "ℕ = free monoid on one generator = initial algebra of `X ↦ 1 + X`"
- category §5.4 A1: free category on a quiver (`Quiver.Path`), and `FinSet` as "free
  finite-coproduct category on one object"
- foundations §2.2 T3: the h-level tower, ordinal-indexed; §3.3.2 admits the index set is
  the ordinals

All three derivations are the same construction: the free monoid on one generator, equivalently
the free category on the one-loop quiver. **[std]** In a cartesian closed category the free
monoid on `1` exists iff a natural numbers object exists (Lawvere). **[std]** The topos of
finite sets has no NNO. So "free monoid on one generator" is not a move that always applies; it
is the axiom of infinity written as a construction. In MLTT it is the inductive type `ℕ`
(a postulate); in ZF it is the axiom of infinity; in a topos it is the NNO axiom. There is no
foundation in which `ℕ` is derived from arrows alone.

Consequence the six did not draw: **every coordinate of the grid is ℕ-valued.** Arity (algebra
T1, T5), slot count (category §1.1), `κ` (analysis T3), h-level (foundations T3),
categorical level (category S1), dimension (geometry T5), universe level (foundations T2),
shell number itself. Category §3.2 said the coordinate system must sit in shell ≤ 2 of the
arrow: "if the grid ever needs a coordinate that lives deeper than that, the claim fails". It
needs `ℕ`, and `ℕ` is not in any shell of the arrow without an infinity axiom. The self-describing
claim fails by exactly one axiom. This is a fixed, known cost: the crystal has two generators
of different type, a shape (arrow) and an infinite object (`ℕ`, or the ordinals, since the
towers are ordinal-indexed). Analysis had it right and the other five buried it. [spec on the
"exactly one" claim; the rest is standard.]

---

## 2. the move-kind zoo

### 2.1 the identifications

Working through the ~13 proposed new kinds:

**(a) modality (F §2.4) = localization (G §2.5) = project-onto-mirror (C §5.5) = separation /
skeletalization (A D6, G §1.3) = truncation (G T6, F M).** Geometry defines its new kind as
"a left adjoint `L` with fully faithful right adjoint, and a mirror (colocalization)". That
is the definition of a reflective subcategory, i.e. an idempotent monad, i.e. foundations' M
exactly. Geometry's argument for keeping it primitive ("the *choice of `W`* carries the
geometric content, and adjoint completion does not choose anything", §3.5) applies verbatim
to foundations' M (the choice of nucleus / Lawvere-Tierney topology carries the content).
Category's two projections onto the op-mirror are the reflective (free groupoid = localize at
everything) and coreflective (core) halves. Analysis' D6 and T2 `sep` bit are the Kolmogorov
quotient, a reflection. Verdict: **one kind, parametrized**: idempotent monad (reflective) and
its op, idempotent comonad (coreflective: core, cellularization, `♭`, k-ification, sequential
coreflection, `Measure.trim`). Five names, one kind.

**(b) lossy reflection (F §2.5) = `Hom(−, D)` (Alg R4) = P1 Isbell (G) = R5 pairing (A) =
R2/R3/R9 Pontryagin (NT) = axes.md witnesses = category's "bonds" (§8.3.5).** All contravariant
adjunctions that restrict to equivalences on the `D`-reflexive objects. One kind: **dualizing
object**, with parameters (`D`, scaling level) as algebra §2.1 says. One correction to
foundations: its taxonomy row says "contravariant, idempotent". That is true for Galois
connections (posets) and false one h-level up: the double-dual monad `V ↦ V**` on vector
spaces is not idempotent (`V**` is not reflexive when `V` is infinite-dimensional, so
`V** → V****` is not an iso). **[checked, short argument]** The fixed locus (reflexive
objects) still exists; the "square is a modality" slogan is thin-only.

This also answers category §8.3.1. Matroid duality: "A symmetry present at one cell and absent
from the space group is impossible in a crystal". **[std]** For a representable matroid, the
dual is represented by the orthogonal complement of the row space in `k^E`. So matroid duality
is `Hom(−, k)` restricted to the subspace lattice of a fixed `k^E`, i.e. algebra's R4 with
`D = k`, seen through the bases presentation (where it becomes complement on `𝒫(𝒫E)`, which
is category's own guess). Planar duality is Poincaré duality on `S²`, geometry's glide G1. Both
land. The refusal was a cross-seed lookup failure, not a missing generator.

**(c) change of base / deformation (A N1) = change of enrichment (C S3) = change `T` (G T2)
= change doctrine (NT S1) = base change (F §2.6, "not moves: the same crystal seen from a
different origin") = fragment shift (Alg T4) at the doctrine level.** Four seeds call this a
move (analysis: new kind; category: scaling; geometry: translation; number theory: scaling)
and one says it is not a move (foundations §2.6, §3.3.4: "the truth-value object / enrichment
base is a parameter, not a move"). This is a real fork (§5.2 below). My reading: a base change
along `V → W` is a functor `V-Cat → W-Cat`, i.e. it acts on the *whole grid*, not on a cell.
It is a morphism between crystals. Foundations is right, and its own proposal for polymorphs
("a family of crystals, one per polymorph, related by base changes", §3.3.1) is the correct
general picture: polymorphs, Rosetta transport, deformations with special fibre, and the
`2 ↔ [0,∞]` soft/hard split are all base changes. Analysis' point that deformations come as
one-parameter families with a jump at a special fibre is real and un-modelled by anyone; no
seed gave a construction that *outputs* the special fibre, only a list of examples.

**(d) fragment shift (Alg T4).** A translation in the lattice of doctrines (equational ⊂ Horn
⊂ coherent ⊂ FO ⊂ SO), which is a cell of the foundations region, not of algebra. So it is a
translation, in a different grid: an instance of (c). Its payoff (which free constructions
exist) is real but overstated; see §5.5.

**(e) arity extension (Alg T5) = slot count (C §1.1) = `κ` (A T3).** A coordinate, not a
move. ℕ-valued, see §1.3.

**(f) compactify (NT N1).** Number theory's own description: "adjoint completion whose adjoint
is missing". That is not a move kind; it is a *defect record*: a forced move whose codomain
lies outside the category. Same shape as algebra §4.3.3 (algebraic closure is a torsor, not a
functor), geometry S3 (`Top` not closed under mapping spaces), `Grp → Set` having no right
adjoint. These belong in one bucket: **boundary of the cell's category**. Worth recording,
not a generator.

**(g) reciprocity / Lagrangian gluing (NT N2).** A theorem shape: "the global object is maximal
isotropic in the product of its local self-dualities". Compare geometry §2.5 "fibre of a one-way
direction is a cohomology theory" and number theory's own O5 (`Ш`, `Br` as the failure of
local-to-global). N2 is the zero-obstruction case of that composite, with a dualizing-object
witness (b) on each local factor. [spec that it is *exactly* that.] Not a generator of cells;
a statement about one.

**(h) Rosetta transport (NT N3).** Base change along `𝔽₁ → 𝔽_q`, with the source missing.
An instance of (c) whose source object is the predicted one. This relocates `𝔽₁` from "empty
cell" (algebra §4.2.1, NT §3.2) to "missing base of a base change", which is a different kind
of prediction: an eka-element of the *base lattice*, not of the cell lattice.

**(i) average over the family (NT N4).** Analysis S3 (Giry monad) applied to the grid as an
object, along the `atTop` filter on a height/conductor ordering. If category §3 is right that
the grid is a cell, N4 is `Giry ∘ Yoneda` and is a composite. If category §3 is wrong, N4 is
a genuine refusal. So N4 is not a new move; it is a *test* of the self-description claim.
Nobody can currently run it (deriving Katz-Sarnak symmetry types from the grid), but that is
what the self-description claim commits to.

**(j) project onto mirror (C §5.5).** Instance of (a) indexed by a reflection. Category's
criterion (projections exist for lattice automorphisms like op, not anti-automorphisms like
complement) is a good, checkable statement and nobody else has it. Keep the criterion, fold
the kind.

**(k) compounds (C §5.6).** **Survives as genuinely new**, and it is everywhere in the other
five under other names: algebra T3 "interaction law ... a step from a *product* of cells",
analysis' imports ("analysis ⊗ group", "limit ⊗ ℕ", "S3 plus copy/delete"), geometry's
"Riemannian metric needs a line object from root B", number theory's "the distributive law is
the *only* thing gluing them" (§0.2). The precise notion: **[std]** a distributive law between
two monads (Beck) gives a composite monad; semiring = distributive law of the monoid monad over
the commutative-monoid monad; Eckmann-Hilton is the case where the law is forced trivial. Freyd's
tensor of Lawvere theories is the commuting case. A compound is not an adjunction on one
category: it is data on a *pair* of cells, and there can be zero, one, or several distributive
laws. This is the thing foundations' taxonomy structurally cannot see (§2.3).

**(l) symmetrization (A, derived).** Instance of (j), hence (a).

**(m) glide.** Every seed that found one found it as a composite (foundations T4, Girard's
`!A ⊸ B`; algebra "every anti-notion"; geometry Poincaré = P1 ∘ T5 ∘ P4; analysis Stratonovich;
category could not find one on the root). Composite, not primitive. Agreed by all.

### 2.2 the minimal set

What is left after identification, stated as what the move *is* categorically:

| kind | categorical content | acts on | names it absorbed |
|---|---|---|---|
| 1. reflection | an involutive equivalence (op per slot; complement at `V = Prop`; slot permutations `Sₙ`) | one cell | R1 everywhere, P1-P6, complement |
| 2. free adjunction | `Free ⊣ Forget`, monad not idempotent | one cell | translation (F), add structure/stuff (C), T1 (Alg), totalization (`Maybe`), context extension |
| 3. idempotent adjunction | reflective / coreflective subcategory | one cell | modality, localization, truncation, separation, project-onto-mirror, add property (C), add equation (Alg T2), closure operators (Alg G5) |
| 4. scaling | a self-embedding of the grid into itself, injective, never surjective | the grid | internalize, oidify, categorify, derived, represent, microcosm; the strictness law |
| 5. dualizing-object witness | contravariant adjunction, equivalence on the reflexive locus | a pair of cells | lossy reflection, `Hom(−,D)`, Isbell, Pontryagin, Stone, Gelfand, Galois, Fourier, matroid duality |
| 6. compound | distributive law / tensor of theories | a pair of cells | interaction law, imports, `⊗`, magic square |
| 7. change of base | functor between grids induced by `V → W` or a doctrine map | the whole grid | enrichment change, deformation, fragment shift, Rosetta, polymorph, base change |

Plus, not moves: **coordinates** (ℕ-valued), **defect records** (forced move, no codomain),
**theorem shapes** (reciprocity, Ramsey, averaging, obstruction classes).

Sign is not on the list. Five of six seeds say sign is conditional or derived; algebra §2.1
gives the reason: inversion is the *witness* `G ≅ Gᵒᵖ` at the group cell ("the group cell
sits on a mirror"), and number theory's "op = sign on ℤ" is the same fact. So sign = kind 5
with `D` the group itself, at the cells where op becomes inner. axes.md's "two reflective
generators" should read "one reflection, and the witnesses that make it inner".

### 2.3 does "every move is an adjunction, kind = what the monad does" survive?

For moves that act on one cell inside one category: yes, and better than foundations claimed,
because it coincides with Baez-Dolan's property/structure/stuff (category §5.2) and with
algebra's T1/T2 split. Three vocabularies converge.

But the convergence has a consequence none of the three drew. Under the taxonomy, **add a
property = idempotent monad = modality**, not translation. `CommMon ⊂ Mon` is reflective
(abelianization); `Grp ⊂ Mon` is reflective (group completion); `Poset ⊂ Preorder` is
reflective (Kolmogorov quotient). So the axiom ladders that *look* most crystalline (order
theory, "where the translation lattice is densest", category §2; algebra §3.2's shell) are
nested reflective subcategories, i.e. towers of modalities, not translates of one pattern. What
the taxonomy leaves as "translation" (free, non-idempotent) is exactly: add an operation, add a
sort, add a point. And category §4.1 says the free objects are the combinatorial ones. So
under foundations' own scheme, **translations produce combinatorics, modalities produce axiom
ladders, and the two are different kinds.** That is a real structural claim and it is not what
any seed's tables say.

Where the taxonomy fails: kinds 6 and 7. A distributive law is not an adjunction (it is a
natural transformation between two monads satisfying four axioms); a base change is a 2-functor
between doctrines. And kind 5's "monad" is only idempotent at the poset level (§2.1(b)).

### 2.4 what the minimal set fails to generate

- **Translation groups.** See §3.2. Kinds 2 and 3 are monoids (ordinal-indexed growth in
  foundations §3.3.2's words). The only ℤ-actions found: `Σ` on spectra (after scaling S4),
  Tate twist on motives, Frobenius on function fields, Bott. All in one corner.
- **The aperiodic list.** Cayley-Dickson (a doubling endofunctor with finite range),
  exceptional Lie algebras (compounds of the four CD atoms via the magic square, i.e. kind 6
  on aperiodic inputs), sporadic groups, `𝔽₁`. Kind 6 explains the magic square's *shape*
  but not why CD stops at 4 (Hurwitz), which is a theorem, i.e. a vacancy in category's sense.
- **The special fibre of a deformation** (analysis §6): no seed has a construction whose
  output is "where the symmetry jumps".
- **Cost / computation** (foundations §3.3.3, number theory §3.3.5): both flag it, neither
  places it, and it is not a move of any kind above. Whether it belongs in the crystal is
  {{user}}'s call; noting only that two regions independently hit it.

---

## 3. the crystal analogy

### 3.1 what it predicted that "generators + relations" would not

Go through the crystallographic vocabulary and ask whether each piece did work:

| crystal word | did work? | verdict |
|---|---|---|
| point group / reflection | yes: co-Heyting, `InnerMeasure`, `kernImage`, cofree column, colocalization column, Artinian, comonad, cooperad. This is the reflect-across-and-look move and it produces the library gaps. | **load-bearing** |
| Wyckoff position | fixed locus of an involution. Plain gen+rel has it. Category's criterion for which reflections have a *neighbourhood* on the mirror is new, but does not need the word. | decorative |
| vacancy | a cell emptied by theorem (Joyal, Eckmann-Hilton, thin topos, mutual distributivity). Gen+rel: a relation. | decorative, but a useful bookkeeping tag |
| unit cell | algebra's monoid regenerating under scaling is the microcosm principle. That is *self-similarity*, not tiling. | wrong word, right observation |
| translation lattice | almost absent, §3.2 | **false** |
| glide | every instance found is a composite | fine as a name for a composite |
| polymorph | UA/UIP, CH/¬CH, AC/AD. Standard model theory says: the theory is not categorical. The crystal word adds the wrong intuition (composition should determine structure). | **actively misleading** |
| quasicrystal | three sightings, three different phenomena, §3.3 | **overloaded** |
| site symmetry ≤ space group | category §8.3.1 uses it as a constraint. **[std]** Frucht: every finite group is `Aut` of some graph, so cell-level symmetry is unbounded by any ambient group. The constraint is false for mathematical structures in general; matroid duality is anyway kind 5 (§2.1(b)). | **false as a constraint** |
| defect | Kirby-Siebenmann, k-invariants, char 2, dims 3 and 4, n = 3 strictification, the paradox at each reflect-back. | load-bearing, see §3.4 |

### 3.2 there are almost no translations

A crystal needs a translation *group*. Inventory of what the six called translations:

- foundations T1 (context extension: free commutative monoid, no inverse), T2 (universes,
  ordinal-indexed, one-way), T3 (h-levels, bounded below at −2, one-way), T4 (glide, one-way)
- algebra T1-T5: add operation / equation / law / fragment / arity: all one-way; T2 is a
  modality under §2.3
- geometry T1-T8: enlarge `W` (one-way), change `T` (base change), regularity ladder
  (one-way, with GAGA as the one invertible step on a subcell), separation ladders (one-way),
  dimension `n ↦ n+1` (one-way in `Top`; **invertible on spectra**), truncation (one-way),
  genus (a monoid with one relation), height (one-way)
- analysis T1-T4: axiom toggles and `κ`
- number theory T1-T11: all ring maps out of `ℤ`, none with inverse; T10 Frobenius:
  **a ℤ-action on `𝔽_q[t]`, absent on `ℤ`**
- category T1-T12: Baez-Dolan translations, all forgetful functors; species derivative
  `n ↦ n+1` (no inverse: not every species integrates)

Invertible: `Σ` on spectra (`Σ ⊣ Ω` becomes an equivalence after stabilization S4), the Tate
twist (`ℤ(n)`, a free ℤ-action on motives), Frobenius on function fields, and Bott (a finite
orbit). Four, all in the stable / arithmetic corner, and geometry §3.4 already notes Bott is
the twist folded. So [spec, but the inventory above is what the files contain]: **the
crystalline part of mathematics, in the strict sense of having a translation group, is the
stable part.** Everything else is a one-way growth process with reflections. Foundations §3.3.2
said this for its region ("neither crystal nor quasicrystal; more like a growth process with an
outward direction"); it is true of all six.

### 3.3 "quasicrystal" was three different things

- Geometry §3.4: Bott periodicity as "literally how cut-and-project quasicrystals arise".
  **[std]** Thomason: inverting the Bott element `β ∈ K₂(−; ℤ/q)`, which comes from
  `μ_q = ℤ/q(1)`, recovers étale K-theory. So on the topological side the twist generator
  becomes *isomorphic to* `Σ²`. That is a lattice **quotient** (impose the relation
  `(1, 0) ∼ (0, 2)` between two translation generators after a localization), not a
  cut-and-project (which needs a window and an irrational slice). Cut-and-project produces
  aperiodic order; Bott produces *periodic* order with a smaller period. Wrong word.
- Number theory T10: "locally at every point there is a translation symmetry; globally there
  is none". This *is* the defining local-isomorphism property of quasicrystals, so the word
  fits. But the seed offers no higher-dimensional lattice and no window; the reading is a
  metaphor until someone names them. Borger's λ-rings are the candidate (impose all local
  Frobenius lifts at once), and under Borger `ℤ` has the trivial λ-structure, so the
  "[EMPTY] global Frobenius on ℤ" is filled by `id`. Number theory cites Borger in the same
  section and does not notice that this contradicts its own [EMPTY] tag. See §7.
- Algebra §2.6: Cayley-Dickson "terminates after four steps ... this is quasicrystal
  behavior". A finite chain hitting a theorem (Hurwitz) is neither periodic nor aperiodic
  order; it is a vacancy at step 5. Wrong word.

One of three sightings is a quasicrystal in the technical sense. The "3× independent
convergence" is a convergence on a fashionable word.

### 3.4 what actually converged: inflation with defects

The six do converge on a structural claim, and it is not "lattice":

- foundations §2.3: internalization is "an injective, non-surjective self-embedding, and
  forcing surjectivity yields a paradox" (the strictness law; Lawvere fixed point).
- algebra §1.2: the monoid regenerates under scaling (monoid in `V`, many-object monoid);
  §3.3: the categorified commutativity is "a whole smaller periodic table of its own".
- category §4.3: species composition fixed points (`T = X · E(T)`) are "ordered by
  self-similarity, not by translation"; §7.3: strictification fails at `n = 3`.
- geometry §2.3: `S2` runs the region inside itself; cohesion recurs at successive levels
  ("Aufhebung").
- analysis §4: filter-of-filter, measure-of-measure; the fixed points of scaling (Gaussian,
  Brownian, fractals) "form a cell type of their own".

That is a **substitution system**: apply the scaling, get the pattern again at a larger scale,
with a defect wherever the copy is forced to be exact (Girard / Russell / Löb at the reflect-back;
Eckmann-Hilton at the interchange; Gray at n = 3; characteristic 2 where the eigen-split fails).
Penrose-type quasicrystals *are* substitution systems, so category §4.3's parallel is the one
that is exact, and it is exact for a reason unrelated to translations.

The prediction this makes that gen+rel does not [spec]: **the defects recur at the same
relative position at each inflation level.** Checkable instances the seeds already contain:
the strictness law recurring at every judgment form (foundations §2.3 table, nine rows, all
with a paradox in the last column); the eigen-split degenerating at characteristic 2 at
every level it is applied (Lie/Jordan, Sym/Λ, divided powers). Instances nobody checked: does
the h-level tower have a phase change at a fixed level analogous to Gordon-Power-Street's
n = 3? Does the Baez-Dolan `n + 2` stabilization have an analogue in the universe tower?

Recommendation: drop "crystal" and "lattice". Keep "point group" (it is doing the work) and
replace "translation" with "inflation" (scaling) plus "growth" (one-way adjunctions). Keep
"quasicrystal" only for number fields, and only once someone names the window.

---

## 4. where they contradict each other

### 4.1 add / mul: a naming collision, not a disagreement

axes.md §4: `to_additive` is "the canonical false positive". Number theory §3.4: "'Fake axis'
is right for `to_additive`'s notational relabeling and wrong for the exp/log family." Algebra
§5: "`to_additive` is R3 on a signature with one operation, i.e. trivial." Analysis §8:
`[0,1]_× ≅ [0,∞]_+` via `−log` is "presentation, not reflection".

These are four statements about three different objects:
1. renaming the single operation of a one-op signature (axes.md, algebra): trivially not an
   axis, agreed by all;
2. an order anti-isomorphism composed with `exp` between two valuation conventions
   (analysis, number theory R10 second half): a presentation, agreed;
3. `log : 1 + pℤ_p ≅ pℤ_p` and Witt vectors rebuilding `+` from `×` (number theory R10 first
   half): a genuine local isomorphism between the two monoid structures of a *rig*, which is
   axes.md §6.10's own "the real axis in this neighbourhood ... the interaction of *two*
   monoidal structures on one object".

So number theory and axes.md agree once the word is split. The content is kind 6 (compound:
the distributive law), and "partial reflection" is number theory's name for "the compound has
a local witness". No fork here.

### 4.2 is change of base a move? (real fork)

Foundations: no (a parameter; origin shift). Analysis, category, geometry, number theory: yes,
under four different kind-names. §2.1(c) argues foundations is right: it acts on the grid, not
on a cell. Consequence either way that the four did not face: if base change is a move, then
the "one crystal" contains all its polymorphs as cells, and "empty cell" must be indexed by
which polymorph you are in, so CH-dependent cells (geometry §3.4.4, analysis refusal 3,
foundations §3.3.1) are not empty or full but *both*. If base change is not a move, there are
many crystals and the project must pick one (the Lean target forces this anyway: geometry
§3.4.4 says so). Undecidable from the files; it is a design decision, and it is {{user}}'s.

### 4.3 localization primitive? no

Geometry §3.5 asks whether localization is "a disguised adjoint completion". It is a reflective
subcategory, which is foundations' M, which is category's A3. Geometry's reason for primitivity
(the choice of `W`) applies to every parametrized kind. Foundations has the better argument
because it says what the *square* of the move is (itself), which is the only thing that
distinguishes it from a free adjunction. Resolved: kind 3.

### 4.4 category theory: region or coordinate system?

Category §3: both, necessarily. Foundations §1.2: adjunction is "the universal move-kind", the
turnstile is the root. Algebra §1.3: category is monoid oidified. Category §1.1: monoid is arrow
with one object. These are consistent: each says the other is one scaling step away, and a
scaling step in either direction is a move, so "the root" is a *coset* under S2, not a point.
The crystal analogy handles this fine (the origin of a lattice is a convention). The real
content of category §3 is its falsifier, "if any coordinate the grid needs turns out to sit
deeper than shell ~3 of the arrow, the claim is wrong", and §1.3 above is the counterexample:
the coordinates are ℕ-valued and ℕ is an axiom. So the answer to the fork is: the coordinate
system is shell ≤ 2 of the arrow **plus ℕ**, and category's claim is wrong by exactly the
amount that analysis' `⊗ ℕ` is right.

### 4.5 archimedean / ultrametric

axes.md §6.9: an axis. Geometry §1.3 and analysis T4: a column of the quantale grid (`+` vs
`max` on `[0,∞]`). Number theory §3.4: one anomalous cell in an Ostrowski-certified row. These
agree: the tensor choice is a coordinate value, and the places of `ℚ` are one coordinate value
each (`max` at every `p`, `+` at `∞`). Three against one; axes.md is superseded.

### 4.6 algebra's "left adjoint exists iff Horn" is false as stated

Algebra §2.4: "**The left adjoint exists iff the target cell is still in the Horn fragment**",
called "the sharpest single consistency check in this document". One direction holds (a
quasivariety is reflective in its variety, **[std]**). The converse fails: torsion-free
divisible abelian groups (= `ℚ`-vector spaces) are reflective in `Ab` via `− ⊗ ℚ`, and
divisibility (`∀x ∃y, ny = x`) is not Horn, and the class is not closed under subgroups
(`ℤ ⊂ ℚ`). **[checked, short argument]** Algebra's own §4.1 supplies a second counterexample:
"localization: G1 into `S⁻¹R`" is a reflection onto rings where `S` is invertible, also not
Horn in the ring signature. The correct statement: quasivariety ⇒ reflective; reflective and
closed under subobjects ⇒ quasivariety. The `Field` prediction survives (not closed under
products, so not reflective for that reason).

### 4.7 number theory contradicts itself on the global Frobenius

T10 tags "a global Frobenius on ℤ" [EMPTY]. §3.2 then cites Borger, under whom "𝔽₁-structure
= λ-ring structure = compatible Frobenius lifts", and ℤ is a λ-ring with all Adams operations
trivial. So the cell is occupied by the identity. Whether "occupied by `id`" counts is the
address problem (§7), and the seed should say which it means.

### 4.8 the point group is not a product

axes.md §8.1 writes `(ℤ/2)^k × (ℤ/2)^s ⋊ Aut(Σ)`. Analysis §2: Fourier conjugates
local ↔ ∞ into smooth ↔ decay, so "the point group is non-abelian here"; and R1 ∘ R2 is the
identity on finite measures. axes.md §6.5 itself lists the Koszul sign as a non-commutation.
So the group is not a product; nobody computed it; analysis flagged computing it as "a
concrete next task". Still undone.

---

## 5. what's untested

### 5.1 checkable, not checked

- **Hofmann-Seal-Tholen's own tables** for the `(𝕋, 𝒱)` grid. Geometry and analysis both
  present `?` cells and both say "check the book". Neither did. This is the single cheapest
  literature check in the six files and it directly tests whether the grid's empty cells are
  empty.
- **Imrich-Izbicki's count** of associative graph products (category §5.6, §10). One paper.
- **Pirashvili's `FinSurj` statement** (category §4.4).
- **`field.rs`.** Algebra §4.3.1 derives that the repo's field theory has only the trivial
  model. **[checked]** `crates/motif/src/theories/field.rs` lines 63-71 and 84-93: `mul(a,
  mulinv(a)) = one` for all `a` together with `mul(zero, a) = zero`; at `a = zero` this gives
  `zero = one`. The header comment says "meadow convention: `mulinv(zero) = zero`" but that
  axiom is not present and the meadow axiom is `x · x · x⁻¹ = x`, not `x · x⁻¹ = 1`. The
  three tests in the file pass because they never instantiate `a` at `zero`. Not fixed here.
- **Thin topos collapse** (category §7.2, "not carefully checked"). **[checked]** In a
  preorder every arrow is mono, so `Sub(1)` is the whole poset; `Hom(1, Ω)` has at most one
  element; a subobject classifier forces `Sub(1) ≅ Hom(1, Ω)`, so the poset has one element.
  Holds.
- **Erdős-Sierpiński under CH, Reyes 2012, Matthews 1994, Joyal's lemma, Gordon-Power-Street,
  Barr 1970, Lawvere 1973, Thomason 1985.** All [from memory] in the seeds. All match my memory
  too; none opened during this pass.
- **Foundations' "T2 = consistency strength = order of logic"** rests on the empirical
  linearity of consistency strength for *natural* theories; the seed flags it as open. Fine.
- **Analysis' partial topology** (`(¬refl, trans, V = 2)`). Not relocatable by me (§7); the
  one headline empty cell I could not dissolve. Check whether HST treat non-unital lax
  algebras.

### 5.2 the OEIS protocol

Category §4.2: "a predicted empty cell should come with a predicted counting sequence ...
That's a concrete protocol, not a metaphor."

It is real, with three limits the seed does not state:

1. **It is defined only for cells with finite models on finite carriers.** Species need
   "structures on a finite set". Of the six headline empty cells, none qualifies (membership
   type, `𝔽₁`, locale Hausdorff, partial topology, Hilbert 12, co-multicategory); of
   category's own §8.2 list it concedes four of eight. The protocol works in the
   algebra / order / combinatorics corner, which is where the grid is already densest and least
   in doubt. It cannot test the interesting predictions.
2. **A counting sequence does not determine the cell.** Two theories with the same finite
   spectrum (e.g. an equational and a Horn presentation with identical finite models) get one
   sequence. So a hit in OEIS attached to another name is *either* a discovered bond *or*
   evidence the two "cells" are one address (§7). Both outcomes are informative; the protocol
   must say in advance which it is testing.
3. **Sequences for small algebraic cells are known to tiny `n`** (groups, semigroups,
   quasigroups, loops, quandles, categories-with-n-morphisms, labeled topologies all have OEIS
   entries [from memory; verify IDs before use]). A predicted sequence with four terms will
   match many entries. Need ≥ 6 terms, which for one binary operation means brute force to
   `n = 5` or `6`, feasible.

An illustration of what it *can* find: labeled finite topologies and labeled preorders are the
same OEIS sequence [from memory], which is Alexandrov's bond between two cells of two regions.
That is exactly the kind of result the protocol is for, and it was found decades ago by
counting.

### 5.3 methodological hole: reflection images are never empty

Category §3.4: "comonad/coalgebra ... cooperad, co-Heyting ... Artinian from Noetherian ...
Each is an op-image that was populated *after* and *because of* its mirror. Those are
eka-elements." Geometry §3.3 lists co-Heyting as "the periodic-table evidence standard working
once" (foundations §3.1 too).

An op-image is filled *by construction*: every theorem about monads dualizes to comonads
mechanically. What was empty was attention, not the cell. Counting reflection images as
predictions inflates the hit rate to 100% for free. The evidence standard must exclude cells
reached from an occupied cell by an invertible move (kinds 1 and, on their fixed locus, 5).
Only cells reached by non-invertible moves (kinds 2, 3, 4, 6) can be genuinely empty. Under
that rule, the six files' list of "empty, then filled" shrinks to: condensed sets (a new `T`,
kind 7), δ-rings (kind 2-ish, a new operation), synthetic AG (kind 4), measurable Gelfand
(kind 5, on a new `T`). All four are retrodictions: nobody wrote the cell down before it was
filled. **There is not one pre-registered prediction in the six files.** The
"empty cells keep turning out real" clause of the project's own success criterion has
never been exercised.

---

## 6. the kill-shot assumption

Candidates considered:

- *"Composition determines structure"* (attacked by polymorphs). Survivable: pick a
  metatheory, which the Lean target forces anyway. Cost, not kill.
- *"ℕ is derivable"* (§1.3). Already false, but survivable as one declared axiom. Cost, not
  kill.
- *"Translations form a group"* (§3.2). False, kills the analogy, not the project.
- *"Empty cells turn out real"* (§5.3). Untested, not yet false.

The one that kills the project if false: **a concept has a unique address in the grid** (the
map from named mathematics to cells is a function). Without it, "empty" is undefined
(empty in one coordinate system, full in another), and "seems complete" is unfalsifiable
(any stray concept can be relocated). The six files contain the counterexamples:

- algebra §3.2: group "sits where three fragment-addresses coincide"; §4.3.4: invariants are
  "the *coordinates* the table should be indexed by", i.e. the seed notices it lacks a
  coordinate notion;
- geometry T5: "dimension" is "a co-occupied cell" with eight definitions; §3.3.2: locale
  Hausdorff has "4+ competing occupants"; §3.2: Riemannian metric is "S5 then a section of
  `S²T*`; needs a line object from root B", a two-region address;
- category §8.3.3: weak n-category, "the address is fine but the definition is a comparison
  problem", and its own proposed fix is "the different definitions are the same cell in
  different coordinates", which presupposes coordinate changes that §2.1(c) shows nobody can
  classify;
- number theory §0.3: Lubin-Tate is "one object in one cell reached from two regions", offered
  as evidence for a shared root, equally evidence that addresses are not unique;
- matroids: bases / circuits / rank / closure / flats are cryptomorphic, the textbook example,
  in the region that proposed the OEIS test.

And the headline empty cells, one per seed, under relocation:

| seed | "empty" cell | relocation |
|---|---|---|
| foundations | membership type `a : A` in intensional TT | occupied by the cumulative hierarchy HIT `V` with `∈ : V → V → Prop` (HoTT book ch. 10) [from memory]; empty at the "judgment internalized as type former" coordinate, full at the "set theory inside type theory" coordinate |
| algebra | `𝔽₁` | co-occupied (Soulé, Deitmar, Connes-Consani, Borger, Lorscheid); `𝔽₁`-modules = pointed sets is a full cell the seed itself names; empty only in the *field* coordinate |
| geometry | locale Hausdorff | over-occupied, the opposite failure |
| analysis | partial topology | **could not relocate** |
| number theory | Hilbert 12 real quadratic; global Frobenius on `ℤ` | the first is a century-old open problem the grid re-derived, and Dasgupta-Kakde / Brumer-Stark occupy it in a p-adic coordinate; the second is filled by `id` under Borger (§4.7) |
| category | co-multicategory | an op-image (§5.3), filled by construction; what is empty is interest |

Five of six dissolve. If that ratio holds across the ~40 empties in the six files, the grid
has no predictions, only a relocation game. This is the assumption to test first, and it is
testable (§8).

---

## 7. what survives

Stated as tightly as I can, with the evidence standard for each:

1. **One shape, `Hom : A → B → V`.** Five seeds; three ladders align term by term.
   [grounded in the files' tables]
2. **One import the shape cannot make: `ℕ`** (an NNO; the towers are ordinal-indexed). Every
   grid coordinate is ℕ-valued. [std for the NNO fact; the "every coordinate" claim is read
   off the six files]
3. **One reflection (op, slot-indexed), plus complement at `V = Prop`, plus `Sₙ` at `n`
   slots.** Sign is op's witness at the group cell. Everything else called a duality is a
   dualizing-object witness, matroid duality included. [files + §2.1(b)]
4. **Seven kinds** (§2.2), of which 1-5 act on cells and are adjunction-shaped, 6 is binary
   (distributive law), 7 acts on the grid. [spec on the exact boundaries; the identifications
   in §2.1 are each checkable]
5. **Add-property is a modality, not a translation.** The dense axiom ladders are nested
   reflective subcategories. Free (non-idempotent) moves produce combinatorial objects.
   [follows from foundations §2.7 + category §5.2 + algebra §2.2, none of which drew it]
6. **Inflation with recurring defects** is the structure that converged, not a lattice.
   Translation groups exist only after stabilization and in arithmetic. [inventory §3.2;
   the "recurring in the same position" claim is spec]
7. **Analysis and geometry B independently landed on a published two-parameter grid**
   (Hofmann-Seal-Tholen). It is the one place a periodic table already exists in print with
   empty cells, and nobody opened it.
8. **The compound is where regions meet.** Every "import" in the six is a distributive law
   between two cells. [spec that *every* one is; each named instance is standard]

What died: "crystal" as lattice; "one crystal"; "quasicrystal" as a shared mechanism; sign as
a root reflection; localization / modality / truncation / separation / projection as separate
kinds; compactify, reciprocity, averaging as move kinds; algebra's Horn iff; category's site
symmetry constraint; category's coordinate system sitting inside the arrow's shell ≤ 2;
"empty cells keep turning out real" as a claim anyone has yet tested.

---

## 8. the honest next experiment

Smallest thing that distinguishes "this works" from "this is pattern-matching", and it also
tests the kill-shot directly.

**Mechanize algebra §3.2 and run the OEIS protocol on it.**

1. Enumerate every equation between terms of depth ≤ 2 in one binary operation, up to
   variable renaming and op (algebra did this by hand and got ~15 rows, three marked unnamed;
   `motif` already enumerates the terms, `crates/motif/CLAUDE.md`).
2. For each equation, count models on carriers of size 1 to 6 up to isomorphism (brute force
   is fine at these sizes; a model finder if not).
3. Pre-register, before looking anything up:
   - which rows algebra called *named* and which *unnamed*;
   - the success criterion: an *unnamed* row whose sequence is in OEIS attached to a concept
     nobody calls a magma variety (a bond found by counting);
   - the failure criterion: every unnamed row's sequence is absent, or coincides with a named
     row's sequence (in which case the two rows are one address and the kill-shot fires at
     shell 1 of the simplest region).
4. Look up. Report which of the three outcomes each row produced.

Why this one: it is the only place in the six files where the shell is claimed finite, the
enumeration is claimed computable, the counting functor is defined, and the tooling exists in
this repo. It costs an afternoon. It tests: whether a shell can be enumerated mechanically at
all (the project's construction premise), whether "unnamed cell" carries content (the evidence
standard), and whether syntactically distinct cells are distinct (the kill-shot). If two
different depth-2 equations have identical model counts to `n = 6`, that is either a theorem
(they are equivalent, and the shell is smaller than algebra counted) or the address problem in
its simplest form, and either way the project learns which before touching anything harder.

The second-cheapest experiment, for the record: open Hofmann-Seal-Tholen and fill in the `?`
cells of the grid two seeds converged on. That tests whether the one periodic table already in
print has empty cells at all.
