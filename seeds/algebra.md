# seed: algebra

Root, generators, first shell, and sanity check for the algebra region
(universal algebra, groups/rings/fields/modules, linear algebra, representation theory,
homological algebra, commutative algebra). Derived from scratch; `mathlib-study/` was read
afterwards as a cross-check, not as a starting point.

**Status.** Everything here is a proposal. Tags:

- **[std]** a standard theorem or definition (named so it can be looked up); not re-proved here.
- **[derived]** a short argument given inline; check it, it is mine.
- **[spec]** speculation: a pattern I think holds, with no proof or source behind it.
- **[checked: …]** read directly from mathlib source or this repo during this pass.

The crystal words used: *reflection* (involution), *translation* (one step, same pattern),
*scaling* (pattern applied to itself), *glide* (reflection + shift that is a symmetry when
neither half is), *one-way* (a direction with no inverse), *aperiodic* (ordered, no translation).

---

## 1. Root

### 1.1 The layered answer

There is one root, seen at three magnifications:

| level | what it is | name |
|---|---|---|
| origin | a bare carrier, no operations, no equations | `Set` (the empty theory) |
| seed | one binary operation on the carrier | magma |
| unit cell | the smallest cell that is a fixed point of the scaling moves (§2.3) | monoid |
| meta-root | what a cell *is*: a signature (operations with arities) plus equations between composite operations | equational theory (Lawvere theory / finitary monad) **[std]** |

The seed and the meta-root are the same claim at two levels: the primitive act of algebra is
**write down an operation, then equate two composites of operations**. Nothing in the
region needs a third primitive *as long as it stays equational* (§1.4 is about what leaves).

This is exactly what this repo already encodes: `Signature` = ops with arities, `Theory` =
signature + equational axioms **[checked: crates/motif/src/signature.rs, theory.rs]**. So the
project's own data model is already the meta-root, which is mild evidence the choice is
natural rather than mine.

### 1.2 Why the unit cell is the monoid, not the magma or the group

A crystal's unit cell should be the pattern that reappears when you apply the scaling moves
to it. Monoid is the only small cell that does:

- monoid in `(Set, ×)` = monoid; in `(Ab, ⊗)` = ring; in `(R-Mod, ⊗)` = R-algebra; in
  `(End C, ∘)` = monad; in `(Sym seq, ∘)` = operad; in `(Ch R, ⊗)` = dg-algebra;
  in `(Cat, ×)` = strict monoidal category **[std]**;
- "monoid with many objects" = category; and the ambient "monoidal category" needed to say
  "monoid in V" is itself a (pseudo)monoid in `Cat` **[std]**.

Magma does not regenerate itself this way (a "magma in V" exists but a "magma with many
objects" has no composition to be a category with). Group does regenerate, but
group-objects collapse in exactly the places monoid-objects do not: a group object in `Grp`
is an abelian group, a group object in `Pos` has a discrete order (§2.6), a group object in
`Ab` is just an abelian group **[std, Eckmann–Hilton]**. Those collapses are informative cells
(§4.2) but they mean group is not the stable pattern. Monoid is.

**[spec]** So: the seed of algebra is *an associative unital operation*, and everything else
is that seed moved by the generators. Associativity is the first equation for a structural
reason: it is the one that lets the operation be read as *composition*, which is what the
many-objects scaling needs.

### 1.3 Is it the same root as other regions'?

**[spec, with named evidence]** Yes for category theory, order, and the algebraic half of
topology; no for topology-as-such and for analysis. Reasons:

- **Category theory** = the seed under the many-objects scaling (§2.3 S2). A category is a
  monoid whose multiplication is partial along a typing; a monoid is a one-object category
  **[std]**. Same generators apply at both levels (op, sub/quotient, free/forget, adjoints).
- **Order** = the seed one step *down* the categorification ladder (§2.3 S3⁻¹): a preorder is a
  category with at most one arrow between objects (a `(0,1)`-category) **[std]**. And the order
  region's own algebraic content lands in algebra's cells directly: semilattice =
  idempotent commutative semigroup, lattice = two of them with absorption, Boolean algebra =
  Boolean ring **[std]**. The root of order theory ("a relation") is the root of algebra
  ("an operation `A×A → A`") with codomain moved from `A` to `Prop`, which is the data→Prop
  one-way direction applied to the root itself.
- **Topology, algebraic half**: compact Hausdorff spaces are the algebras of the ultrafilter
  monad **[std, Manes]**, i.e. an (infinitary) equational theory; locales are the opposite of
  frames, which are infinitary algebras; sober spaces ≃ spatial locales **[std]**. So the parts
  of topology that reach the algebra root do so through one extra generator: **arity beyond
  finite** (§2.2 T5). Topological spaces themselves do not: `Top → Set` is not monadic
  **[std]**. That is a real "refuses to land", not a gap.
- **Numbers**: ℕ = free monoid on one generator = initial algebra of `X ↦ 1 + X`; ℤ = group
  completion of ℕ; ℚ = fraction field of ℤ; ℝ = completion; ℂ = algebraic closure **[std]**.
  Every rung is a one-way move (§2.5) applied at the root. The number tower is not a
  separate region; it is the free/complete edges leaving the origin. (ℂ is the exception:
  algebraic closure is not a functor, see §4.3.)

Where the evidence cuts the other way: the sub-study summary of the seven non-algebra
mathlib files found that mathlib shares *no machinery* between algebra and the other
regions (monoids exist three times: `Monoid`, `SingleObj`, `MonObj`, bridged by hand;
measure copies topology's shape with the opposite convention). That is evidence about
mathlib, not about mathematics; but it means the claim "one root" has never been *built*, only
observed.

### 1.4 What the root does not reach

Three things, and they are of different kinds:

1. **Non-equational theories.** Fields (`x ≠ 0 → x·x⁻¹ = 1`), integral domains
   (`ab = 0 → a = 0 ∨ b = 0`), local rings, simple groups, Noetherian rings, algebraically
   closed fields, division rings. These are theories in a *stronger logic* than equations.
   The move that reaches them is a new kind of generator (§2.2 T4, "fragment shift") and the
   cost of forcing them back into equational shape is a junk axiom (§2.5 G3).
2. **Constructions between cells** (free, localization, completion, Spec, derived functors,
   induced representations). These are not cells; they are the *edges* of the table. Whole
   subfields (homological algebra, representation theory) are the study of edges, not of
   cells (§4.1).
3. **Aperiodic objects**: the exceptional Lie algebras, the octonions, the sporadic simple
   groups, 𝔽₁ (§4.3).

---

## 2. Generators

Six kinds. The first three are the crystal's proposed vocabulary; the last three are ones the
region needed that the vocabulary did not have.

### 2.1 Reflections (point group)

**R1. op** (reverse the operation). Acts on a magma as `x ∗ᵒᵖ y := y ∗ x`. Fixed points:
commutative cells. It is one reflection, but the scaling generators conjugate it to every
level, and at each level it has a different classical name:

| level | R1 looks like |
|---|---|
| carrier | `Mᵒᵖ`, `Rᵒᵖ`, left/right modules, left/right ideals, left/right cancellative, left/right distributive, left/right near-rings |
| category of models | sub ↔ quotient, kernel ↔ cokernel, mono ↔ epi, generators ↔ relations, projective ↔ injective, limit ↔ colimit, Noetherian ↔ Artinian (ACC ↔ DCC) |
| ambient monoidal category | monoid ↔ comonoid: algebra ↔ coalgebra, ring ↔ coring, module ↔ comodule, ideal ↔ coideal, tensor algebra ↔ cofree (shuffle) coalgebra, group ring `k[G]` ↔ function algebra `kᴳ` |
| 2-category | left ↔ right adjoint, monad ↔ comonad, induction ↔ coinduction |

**[spec]** That these are *one* reflection and not four is the claim; the evidence is that each
row is obtained from the one above by applying a scaling (§2.3) and then R1. The
`mathlib-study/axes.md` catalogue reached the same identification for the first two rows from
the mathlib side.

R1 is *free*: it always exists and by itself says nothing. It becomes a theorem only when
something identifies `Cᵒᵖ` with something familiar. Two facts worth stating as the pattern
for all such witnesses:

- **Groups are op-invisible because inversion is a witness**: `x ↦ x⁻¹` is an isomorphism
  `G ≅ Gᵒᵖ` **[std]**. Monoids and rings have no such map in general; a ring is isomorphic to
  its opposite iff it has an anti-automorphism (transpose, star, conjugation). So "why does
  group theory never talk about left vs right groups, while ring theory talks about left vs
  right modules constantly" has a one-line answer: the group cell sits on a mirror.
- **The origin is not self-dual**: `Setᵒᵖ ≃ CABA` (complete atomic Boolean algebras)
  **[std, Lindenbaum–Tarski]**. Applying R1 to the root lands on a cell deep in the table
  (infinitary + two operations + complement). Every later left/right asymmetry in the region
  (subobjects of a set are predicates, quotients are equivalence relations; free objects
  exist, cofree ones mostly don't) is downstream of this.

**R2. sign / inversion** (`x ↦ −x`, `x ↦ x⁻¹`). Only defined once an inverse exists, so it is a
reflection *conditional on* the cell having reached "group". Fixed points: 2-torsion. On a
linear object with 2 invertible it produces a ℤ/2-grading (even/odd) **[std]**.

R2 and R1 interact through linearity, and the interaction *generates cells*:

- On an associative algebra `A`, R1 gives `Aᵒᵖ` with product `ba`. Split `(ab, ba)` into
  eigenspaces under the swap: the −1 part is `[a,b] = ab − ba` (Lie algebra `A⁻`), the +1
  part is `ab + ba` (Jordan algebra `A⁺`) **[std]**. **So Lie and Jordan algebras are the two
  eigen-cells of the op reflection on the associative cell**, and both need 2 invertible.
  Prediction checked against known math: in characteristic 2 both degenerate, and the
  literature invented *quadratic* Jordan algebras (McCrimmon) precisely to repair it
  **[std]**. There is no "Lie monoid" because a monoid in `Set` cannot be eigen-split; that
  cell is empty for a reason, not a gap.
- On `V ⊗ V`, the braiding is the R1 of the tensor. Its eigenspaces give symmetric vs
  alternating forms, and quotienting the tensor algebra by them gives `Sym(V)` vs `Λ(V)`
  **[std]**; again characteristic 2 (and p, for divided powers) is where the split fails and
  the literature grew correction cells (divided power algebras, `DividedPower` in mathlib
  **[checked: 6 files]**).

**R3. signature automorphisms** `Aut(Σ)`. For a theory with two binary operations,
swapping them. Fixed points: theories symmetric in the two ops (distributive lattices, where
each op distributes over the other). Rings are *not* fixed: `·` distributes over `+`, not
conversely. This is the internal symmetry that makes a `2×2` interaction grid (§3.3) fold to
three cells.

**R4. `Hom(−, D)` for a dualizing object `D`** (the witnessed dualities). Linear dual
(`D = k`), Pontryagin (`D = S¹` or `ℚ/ℤ` on finite groups), Stone (`D = 2`), Gelfand
(`D = ℂ`), Matlis (`D` = injective hull of the residue field), Grothendieck/Serre
(`D = ω`, derived) **[std]**. Each is a genuine reflection only on the `D`-reflexive objects
(finite-dimensional, finite, compact, Artinian…). **[spec]** Koszul duality
(`A ↦ A^! = Ext_A(k,k)`, sending `Com ↔ Lie`, `Sym ↔ Λ`) is R4 with `D = k` after the derived
scaling; if so the whole family of named dualities in algebra is **one generator with two
parameters: which `D`, and at which scaling level**. The finiteness conditions that keep
recurring in the region (finite-dimensional, finitely generated, Artinian) are then not an
axis but *the domain on which R4 is actually involutive*.

Galois correspondence (subgroups ↔ intermediate fields) and Spec (`CRingᵒᵖ ≃ AffSch`) are
R4-shaped but with `D` a *family* (all fields) rather than one object; whether that is the
same generator I did not settle. **[spec]**

### 2.2 Translations

**T1. add an operation** of arity `n` (with its equations). `Semigroup → Monoid` adds a
`0`-ary op; `Monoid → Group` adds a `1`-ary op; `Ring → ⋆-Ring` adds a `1`-ary op;
`Semiring → Ring` adds `neg`; `AbGrp → Ring` adds a second `2`-ary op. Arity is a
parameter of the step: shell-0 from the origin (§3.1) is indexed by it.

**T2. add an equation** in existing operations. `Monoid → CommMonoid`, `Semigroup → Band`,
`Ring → CommRing`, `Magma → Semigroup`. The set of candidate equations of bounded depth over
a finite signature is finite and enumerable; §3.2 enumerates the small ones.

**T3. add an interaction law** between two structures already on the carrier
(distributivity, absorption, interchange, "`·` is a hom for `+`", "the action is bilinear").
Formally a special case of T2, kept separate because (a) it needs two prior structures, so it
is a step from a *product* of cells, and (b) the candidate laws form a small closed grid
(§3.3) with named degenerate cells (Eckmann–Hilton).

**T4. fragment shift** (new kind, see §2.7). Move the *logic* the axioms are written in:
equational → Horn (`s = t → u = v`) → coherent (`… → … ∨ …`, `⊥`) → first-order → second-order.
Each step opens cells the previous could not name:

| fragment | class name | first algebra cells that appear |
|---|---|---|
| equational | variety | monoid, group, ring, module, Lie algebra, lattice, quandle |
| Horn / quasi-equational | quasivariety | cancellative monoid, torsion-free group, reduced ring, `AddLECancellable` |
| coherent / geometric | (no standard short name) | field, integral domain, local ring, division ring |
| first-order | elementary class | algebraically closed field, real closed field, ordered field |
| second-order / infinitary | — | Noetherian, Artinian, finitely generated, simple, complete, free (as a property) |

**[std]** for the classifications; **[spec]** that this is a *translation* rather than a
change of region: the step is uniform (the same sentence schema gets one more connective) and
it lands on the same kind of thing (a class of structures), which is the translation test.

**T5. arity extension**: finitary → countable (σ) → arbitrary → large. Same signature idea,
infinite operations. Lands on complete lattices, σ-Boolean algebras, compact Hausdorff
spaces (Manes), complete metric spaces as algebras **[std]**. Cells where the free object
fails to exist for size reasons (free complete Boolean algebra on countably many generators
does not exist **[std]**) are the first place the table hits set-theoretic weather.

### 2.3 Scalings

**S1. internalize** (change the ambient category). "monoid in V" for V running over
`Set, Ab, R-Mod, Top, Cat, End(C), Ch(R), sSet, Vectᵒᵖ, CRingᵒᵖ`. The most productive
generator in the region: it turns the single unit cell into ring, algebra, monad, operad,
dg-algebra, topological monoid, coalgebra, Hopf algebra (group object in `CRingᵒᵖ` = affine
group scheme **[std]**), Lie group, group scheme, 2-group.

**S2. many-objects** (horizontal categorification, "oidification"). monoid → category,
group → groupoid, ring → ringoid (`Ab`-enriched category, Mitchell), module → additive
functor `BR → Ab`, algebra → linear category, lattice → finitely (co)complete category,
Heyting algebra → cartesian closed category, frame → topos **[std]**. Morita equivalence is
the statement that `ring ↦ Mod(R)` factors through this move: rings with equivalent module
categories are different one-object presentations of the same ringoid-up-to-idempotent-completion
**[std]**.

**S3. one dimension up** (vertical categorification, equations → isomorphisms + coherence).
monoid → monoidal category → monoidal 2-category; group → 2-group; abelian group → Picard
groupoid; ring → ring category / bipermutative category; vector space → 2-vector space
(Kapranov–Voevodsky); module → module category; representation → 2-representation **[std]**.
The single equation "commutative" does not lift to one cell but to a *ladder*
(braided → sylleptic → symmetric) that stabilizes after `n+2` steps: the Baez–Dolan periodic
table **[std, stabilization hypothesis]**. So one cell of this table contains a whole smaller
periodic table of its own.

**S3′. stable / derived** (the linear flavor of S3: equations → chain homotopies). algebra →
dg / A∞ / E∞-algebra, module → complex, abelian category → derived category, `Hom → RHom`,
`⊗ → ⊗ᴸ`, kernel → fiber, cokernel → cofiber, short exact → fiber sequence **[std]**.
**[spec]** S3 and S3′ are one generator seen from the groupoidal and the stable side; I keep
both names because the region's known concepts split cleanly along the two.

**S4. represent** (hom into `End`). Given a cell-object `A` and an object `X` of the ambient
category, an `A`-action on `X` is a morphism `A → End(X)`. Group → G-set → G-representation,
monoid → M-set, ring → module, algebra → module, Lie algebra → Lie module, Hopf algebra →
module coalgebra. `End(X)` is the universal monoid attached to `X`, so S4 is "the unit cell
evaluated on the ambient category's internal hom". Its fixed point is the object acting on
itself: Cayley for groups, the regular representation, the Yoneda embedding **[std]**.

**S5. coefficients** (the algebra becomes the signature). An `R`-module is an abelian group
with one unary operation per element of `R`; a `G`-set is a set with one unary op per element
of `G` **[std]**. The theory of "`A`-objects" is a new equational theory whose *signature is
`A`*. S4 and S5 are the same move described from the two ends (functor out of `BA` vs
Lawvere theory built from `A`); both names are kept because representation theory speaks S4
and universal algebra speaks S5.

**S6. iterate an adjunction** (resolutions, bar construction, cofibrant replacement).
Applying `Free ⊣ Forget` again and again to an object gives its free resolution / the bar
construction / the cotriple resolution **[std]**. Derived functors are S3′ *along* S6. This is
a scaling because it is an edge of the table applied to its own output.

### 2.4 One-way directions are edge labels, not cells

Every translation T1–T3 is, in the category of models, a *forgetful functor* between two
cells. The one-way directions the crystal vocabulary could not place are properties of
those edges:

**G1. free / forget / cofree.** For an equational step the forgetful functor always has a
left adjoint (free group, free module, polynomial ring, tensor algebra, symmetric algebra,
exterior algebra, group ring, universal enveloping algebra, abelianization, Grothendieck
group) **[std, Birkhoff / adjoint functor theorem]**, and only sometimes a right adjoint
(units `Ring → Grp` is right adjoint to the group ring; torsion subgroup; cofree coalgebra
**[std]**; but `Grp → Set` has no right adjoint **[std]**). **The left adjoint exists iff the
target cell is still in the Horn fragment**: quasivarieties are reflective in their variety
(`Ring → ReducedRing` is `R ↦ R/nilrad`), but `CRing → Field`, `CRing → Domain`,
`CRing → LocalRing` have no reflection because those classes are not closed under products
**[std]**. So T4 (fragment shift) *predicts* which free constructions exist. That is the
sharpest single consistency check in this document, and it is where mathlib's `Field` gets
its trouble (§5).

**G2. stuff / structure / property** (data ↔ Prop). Not a generator: it is the *type* of a
forgetful edge (forgets only properties: full & faithful; forgets structure: faithful;
forgets stuff: neither) **[std, Baez–Dolan]**. In algebra the interesting cases are the ones
where structure is provably property: inverses in a monoid are unique, so "group" as a
property of a monoid and "group" as extra data coincide; same for units. Where it genuinely
is structure (a basis; a splitting of a short exact sequence; an orientation) the two sides
differ by a torsor, and that difference is the content (Vect vs matrices; `Ext¹` classifies
the splittings **[std]**).

**G3. totalize with junk.** Walking T4 backwards: force a coherent theory into equational
shape by picking a value for the undefined case. For fields the literature has done this three
ways and named all three: **meadows** (`0⁻¹ = 0`, axioms `(x⁻¹)⁻¹ = x`, `x·x·x⁻¹ = x`,
Bergstra–Tucker), **common meadows** (adjoin an absorbing `⊥`, i.e. the `WithBot` refinement),
**wheels** (`⊥ = 0/0`, `∞ = 1/0`, Carlström) **[std]**. So "totalization" is not undetermined:
its options are the ways of adding a point, and each lands on a named cell. The junk
axiom `0⁻¹ = 0` in mathlib's `GroupWithZero` is the meadow choice made without the meadow
axioms; see §5 for what happens when the field axioms are kept as-is.

**G4. complete / pro / ind.** Adic completion, profinite completion, power series vs
polynomials, Iwasawa algebra vs group ring, `Ind(C)` and `Pro(C) = Ind(Cᵒᵖ)ᵒᵖ` **[std]**.
`Ind` is "freely add filtered colimits", a G1-type left adjoint one scaling level up; every
variety satisfies `C ≃ Ind(C_fp)` **[std, locally finitely presentable]**. So *finiteness*
(finitely presented, compact object, Noetherian, finite-dimensional) is not an axis: it is
"the part of the cell that was there before completion", and it is also the domain where R4
is involutive.

**G5. closure operators** (algebraic, integral, separable, normal, radical, Zariski closure;
`Subgroup.closure`, ideal generated by). Idempotent monads on the lattice of subobjects
**[std]**. Each is G1 restricted to subobjects of a fixed ambient object.

**[spec]** Claim: G1–G5 are all `Free ⊣ Forget` seen at some scaling level, and the reason
they look like five unrelated one-way directions is that the scaling was not applied
uniformly. If true the table needs one one-way generator, not seven.

### 2.5 Glides

Confirmed present, and with a uniform shape: **every "anti-" notion in algebra is a glide**
(a map that is a homomorphism only after composing with a reflection):

- inversion `G → Gᵒᵖ` is a hom; `G → G` is an anti-hom (glide of R1) **[std]**;
- on an ordered group, inversion is order-*reversing*: a hom `G → Gᵒᵈ` (glide of order-dual).
  **[derived]** A group object in `Pos` (multiplication *and* inversion monotone) is discrete:
  from `x ≤ y` monotone multiplication gives `x⁻¹xy⁻¹ ≤ x⁻¹yy⁻¹`, i.e. `y⁻¹ ≤ x⁻¹`, and
  monotone inversion gives `x⁻¹ ≤ y⁻¹`, so `x⁻¹ = y⁻¹` and `x = y`. So the cell "group in
  `Pos`" collapses, and the actual ordered group lives one glide off it: monoid in `Pos` +
  inversion as an anti-morphism. Neither half (inversion monotone; order reversed) is a
  symmetry of ordered groups; their composite is.
- transpose, `star`, complex conjugation: anti-automorphisms, i.e. isomorphisms `R ≅ Rᵒᵖ`
  (glides of R1 that happen to close up) **[std]**;
- sesquilinear / Hermitian forms: linear in one slot, conjugate-linear in the other (a glide
  in one variance slot) **[std]**;
- antitone Galois connections (subgroups ↔ subfields, ideals ↔ varieties): order-reversing
  bijections, glides of the order-dual, and they are R4-shaped **[std]**.

**[spec]** Rule: a glide appears exactly when a cell is the eigen-split of a reflection but
the split is being observed from a cell that has not yet reached the structure making the
reflection an automorphism. Ordered groups are the clean example: `Pos` has order-dual as an
automorphism, `Grp` has inversion as one, and the ordered group sits in neither cell.

### 2.6 Aperiodic

Things that are ordered but reached by no translation:

- **Cayley–Dickson** `A ↦ A ⊕ A` with twisted product: ℝ → ℂ → ℍ → 𝕆 → 𝕊, losing at each step
  trivial involution → commutativity → associativity → alternativity/division **[std]**. A
  translation that runs *diagonally* (one step in the "doubling" direction, one step *back*
  in the axiom direction) and **terminates after four steps**. A lattice cannot contain a
  translation of finite range; this is quasicrystal behavior.
- The **exceptional Lie algebras** `G₂ F₄ E₆ E₇ E₈` sit outside the four infinite families
  `A_n B_n C_n D_n`, but *do* sit in a small grid of their own, the Freudenthal–Tits magic square
  indexed by pairs of composition algebras **[std]**. So they refuse the main lattice and
  accept a 4×4 tiling built from the terminated Cayley–Dickson ladder.
- The **26 sporadic simple groups** **[std, CFSG]**: the classification is three periodic
  families plus an aperiodic list.
- **First-row anomalies** (hydrogen's problem): the zero ring (`0 = 1`; mathlib excludes it by
  fiat via `Nontrivial` **[checked: mathlib-study/algebra.md §2]**), characteristic 2 (where R2
  is the identity and every eigen-split cell in §2.1 degenerates), 𝔽₂ (`+ = −`), and 𝔽₁ (§4.2).

---

## 3. First shell

### 3.1 Shell 0: from the origin, by arity (T1)

One operation of arity `n`, no equations, and what the first equations there land on:

| arity | bare cell | with its natural first equations |
|---|---|---|
| 0 | pointed set | — |
| 1 | set with an endomap (ℕ-set, discrete dynamical system) | involution (R2 as a cell), idempotent, `M`-set for a monoid `M` (S5) |
| 2 | **magma** (the seed) | §3.2 |
| 3 | ternary magma | **heap** (torsor: `[[abc]de] = [ab[cde]]`, `[aab] = b = [baa]`) **[std, Prüfer–Baer]**; planar ternary ring (projective planes) **[std]**; median algebra; Lie / Jordan triple system **[std]** |
| n | n-ary magma | polyadic (Dörnte) groups **[std]** |
| ω, κ | infinitary | complete lattice, σ-algebra, compact Hausdorff (T5) |

Every row from 0 to n is populated by named mathematics; the ternary row in particular is
*not* exotic (a heap is a group that forgot which element is the identity). Nothing in shell
0 is empty. **[spec]** Mixed-arity signatures with more than one operation of arity ≥ 3 and
no binary operation are the first plausibly empty region, and I know of nothing there.

### 3.2 Shell 1: from the magma, by one equation (T2)

Equations between terms of depth ≤ 2 in one binary operation, up to renaming variables and
up to R1 (left/right). This list is finite; I believe it is the complete list of *named*
ones and have marked the ones I think are unnamed. Depth-3 (e.g. Moufang, Bol, Jordan
identity, Jacobi) is the second shell.

| equation | cell | status |
|---|---|---|
| `xx = x` | band / idempotent magma | named |
| `xy = yx` | commutative magma | named |
| `xy = x` | left-zero semigroup | named (and R1: right-zero) |
| `xy = xx` | — | **[spec] unnamed**; forces `xy = xz`, i.e. `xy = f(x)`: a unary op in disguise, so this cell collapses to arity 1 |
| `(xy)z = x(yz)` | semigroup | named |
| `(xy)z = (xz)y` | right-permutable / right-commutative magma | named |
| `x(yz) = y(xz)` | left-permutable | named (R1 of the above) |
| `(xy)z = x(zy)` | — | **[spec] unnamed** as a standalone; occurs as a case in the classification of "permutation identities" |
| `x(yz) = (xy)(xz)` | left self-distributive: **shelf** | named (knot theory) **[checked: mathlib `Shelf`, `Rack`, `Quandle`]** |
| `(xy)(zw) = (xz)(yw)` | medial / entropic magma | named **[std, Bruck–Murdoch–Toyoda]** |
| `x(xy) = y` | left-involutory ("left keys") | named; with its R1 twin gives Steiner quasigroups ↔ Steiner triple systems **[std]** |
| `(xy)y = x` | right-involutory | named (R1 twin) |
| `x(yx) = y` | — | named as a "semi-symmetric" identity in quasigroup theory |
| `(xy)x = x` | — | **[spec]** unnamed standalone (implies band-like behaviour); part of the axioms of *rectangular bands* |
| `xy = zw` | trivial (all products equal): constant magma | degenerate, named |

Two things about this shell:

1. **It is computable**, and this repo already has the pieces: a `Signature` with one binary op
   and an enumeration of depth-≤2 terms is exactly what `discover_equiv_classes` works over
   **[checked: crates/motif/CLAUDE.md]**. The shell as a table of *theories* rather than a
   table of *expressions* is one step from what the crate does.
2. **The cell that matters most is not on this list.** "Has an identity" and "has inverses"
   are not equations in one binary operation; they are T1 (add a 0-ary / 1-ary op) followed
   by T2. The Horn versions ("left cancellative": `xy = xz → y = z`) and the existential
   version ("divisible": `∀a,b ∃x, ax = b`) are T4 shifts. Quasigroups make divisibility
   equational by adding `\` and `/` to the signature (T1), so the same concept has an address
   in three fragments: quasigroup (equational, signature `∗, \, /`), cancellative + divisible
   magma (Horn + coherent, signature `∗`), and — after adding associativity — group, where the
   three collapse into one **[std]**. That collapse is the reason group theory feels like it has
   one definition: it sits where three fragment-addresses coincide.

### 3.3 Shell 1 for two operations (T3): the interaction grid

Two binary operations `∗, ∘` on one carrier. The candidate laws of depth ≤ 2 relating them:

| law | R3-symmetric? | cells |
|---|---|---|
| `∗` distributes over `∘` (left, right, both) | no | left near-semiring, right near-semiring, semiring/ring (`∗ = ·`, `∘ = +`) **[std]**; `LeftDistribClass`/`RightDistribClass` in mathlib **[checked]**, no near-ring class **[checked: 0 files]** |
| both distribute over each other | yes | distributive lattice **[std]**; for rings, `+` distributing over `·` means `x + yz = (x+y)(x+z)`; with `y = z = 0` this gives `x = x²`, then expanding gives `xz = 0` for all `x, z`, so `x = x² = 0`: **only the zero ring [derived]**, a degenerate cell |
| absorption `x ∗ (x ∘ y) = x` (one side / both) | one side: no; both: yes | both: lattice; one-sided, noncommutative: skew lattices **[std]** |
| interchange `(a∗b)∘(c∗d) = (a∘c)∗(b∘d)` | yes | with both units: **Eckmann–Hilton**, the two operations coincide and are commutative **[std]**; without units: double semigroups / interchange algebras, genuinely populated |
| `∗` is a hom for `∘` in one variable only | no | `∗`-action on the `∘`-structure: this is S4/S5 (module axioms), not a new cell |
| no law | yes | bimagma: populated but structureless |

Empty-or-degenerate cells here are of the good kind: Eckmann–Hilton and "mutual
distributivity for rings" are cells the pattern generates and mathematics has *proven*
collapse. A crystal should record them as occupied-by-a-theorem, not as gaps.

### 3.4 Shell 1 by the other generators, applied once to the unit cell (monoid)

| generator | lands on |
|---|---|
| R1 | `Mᵒᵖ` (a cell isomorphic to the source only on the commutative sub-cell) |
| R2 | undefined (no inverses yet): the reflection does not act; first acts at group |
| R4, `D = 2` (as a monoid) | characters of a monoid; the actual duality only closes on finite abelian groups |
| T1, arity 1 | monoid with involution; `⋆`-monoid; monoid with an endomorphism (a ℕ-action: S5) |
| T1, arity 0 | pointed monoid; monoid with zero (`MulZeroClass`) |
| T1, arity 2 + T3 | semiring (distrib) / lattice (absorption) / rig |
| T2 | commutative monoid; band-monoid (idempotent) = bounded semilattice; monoid with `x² = 1` (Boolean group) |
| T4, Horn | cancellative monoid (left/right/both: three cells; mathlib has `LeftCancelSemigroup`, `RightCancelSemigroup`, no `CancelSemigroup` **[checked: mathlib-study/algebra.md §4.3]**) |
| T4, coherent | monoid with inverses (= group, but the coherent address); "every non-unit is nilpotent" |
| T5 | complete monoid (infinite sums; `ENNReal`-style) |
| S1 | ring, algebra, monad, operad, topological monoid, monoidal category, comonoid |
| S2 | category |
| S3 | monoidal category (then braided, symmetric: the inner periodic table) |
| S3′ | A∞ / E∞ monoid |
| S4 | M-set |
| S5 | the theory of M-sets (one unary op per `m ∈ M`) |
| S6 | bar construction `B M` (nerve of `BM`) |
| G1 left | free monoid on a set (lists); reflect onto CommMonoid (abelianization), onto Group (group completion) |
| G1 right | units of a ring (right adjoint of the monoid-ring), for the `Ring → Mon` edge |
| G2 | "has an identity" as property of a semigroup coincides with identity as data (uniqueness) |
| G3 | not applicable yet (nothing partial) |
| G4 | profinite completion of a monoid; `Ind(Mon_fp) ≃ Mon` |
| G5 | submonoid closure |

Empty cells in this row: **R2** and **G3** do not act at the unit cell (they need a group /
a partial operation), which is a conditional-generator fact, not a gap. The R4 row is the
one where the *reflection exists but closes on almost nothing*; that is the general shape of
witnessed dualities.

---

## 4. Sanity check against known math

### 4.1 Where the subfields land

- **Universal algebra** = the meta-root itself: the study of cells as cells.
- **Group theory**: unit cell + T1(inverse). Everything left/right-free because of the
  inversion mirror (§2.1). Finite group theory's "sporadic" tail is aperiodic (§2.6).
- **Ring theory**: S1(unit cell in `Ab`), equivalently T1+T3 from `AbGrp`. Left/right modules,
  ideals, Noetherian/Artinian are all R1 at the model-category level acting on a cell with no
  inversion mirror.
- **Field theory**: **not a cell of the equational table**; it is the coherent-fragment cell
  reached by T4 from `CRing`, and every free construction into it fails (§2.4 G1). Galois
  theory is R4 on the edge `k → K`.
- **Modules / linear algebra**: S4 (or S5) applied to a ring / a field. What makes linear
  algebra *linear algebra* rather than module theory is that over a field every module is
  free, so the G2 question "basis: structure or property?" has answer "property up to
  torsor", and the whole subject is the study of that torsor (`GL_n`, change of basis,
  determinant = top exterior power = Λ, an R2-eigen-cell).
- **Representation theory**: S4 applied to `(Grp, Vect)`, plus R4 (characters, Tannaka),
  plus the triple adjunction induction ⊣ restriction ⊣ coinduction on each edge of the
  subgroup lattice. It is the study of *edges* (functors `BG → Vect`), not of a cell.
- **Homological algebra**: S3′ applied to the R1 pair (sub, quotient) at the model-category
  level, computed by S6. `Ext`, `Tor` are S3′ of the two halves of the closed structure
  `Hom ⊣ ⊗`. Exactness = where the two R1-mirror-images (kernel, image) meet. Again a subject
  about edges.
- **Commutative algebra**: the cell `CRing` with its subobject lattice (ideals = congruences),
  its reflections (localization: G1 into `S⁻¹R`; completion: G4; integral closure: G5), its R4
  (Spec), and the second-order T4 cells (Noetherian, regular, Cohen–Macaulay: the depth of
  fragment climbs steadily through the subject).

### 4.2 Empty cells (predictions), most interesting first

1. **𝔽₁, the field with one element.** The row of finite fields `𝔽_q` is indexed by prime
   powers; the pattern `GL_n(𝔽_q) → S_n`, `𝔽_q[x]`-counting → set-counting as `q → 1` names an
   address that the classical definition (a field has `0 ≠ 1`) leaves empty **[std, Tits]**.
   Seventy years of proposals (Soulé, Connes–Consani, Durov, Lorscheid) and no canonical
   occupant. This is Mendeleev's eka-silicon: an address the grid insists on, that the
   current axioms forbid. In this table's language: `𝔽₁` is the object at which S5 (a module
   over 𝔽₁ = a pointed set) and the number tower's origin coincide; the cell is "the unit cell
   viewed as a field", which the fragment T4 cannot name because "field" is coherent and the
   unit cell is equational.
2. **The third symmetry cell of the tensor algebra. [spec]** The braiding on `V⊗V` has two
   eigen-cells (`Sym`, `Λ`). On `V⊗V⊗V` the symmetric group `S₃` has three irreducibles; the
   trivial and sign ones give `Sym³` and `Λ³`, the two-dimensional one gives the Schur functor
   `S_(2,1)`. The functor exists; a *graded algebra* that is to `S_(2,1)` what `Sym(V)` is to
   the trivial representation does not, as far as I know. The pattern says there should be a
   "mixed-symmetry algebra" cell; I could not name an occupant and did not check the plethysm
   literature deeply.
3. **2-field. [spec]** S3 applied to `Field`: 2-vector spaces, 2-rings, 2-groups all exist;
   a canonical "2-field" does not. Consistent with §1.4: `Field` is not an equational cell, so
   the categorification move (which lifts *equations* to isomorphisms) has nothing to lift.
   A cell predicted by the grid *and* predicted empty by the fragment axis. That double
   prediction is a good test of whether the axes are right.
4. **Cofield / co-group-with-zero. [spec]** R1 at the ambient level applied to `Field`. Same
   diagnosis as 3.
5. **Ordered group as a group object in `Pos`**: provably empty (§2.5), occupant lives at the
   glide.
6. **Near-ring, quasigroup, loop, heap, meadow, medial magma in mathlib**: all named cells,
   all absent **[checked: 0 files each; `HierarchyDesign.lean:39` names `Loop` and `Quasigroup`
   as deliberately not present]**. Library gaps, not math gaps.
7. **Right adjoints along the shell**: cofree objects for most edges (§2.4 G1) — sometimes
   provably absent (`Grp → Set`), sometimes just unnamed. Which is which is not settled per
   edge and is exactly the kind of bookkeeping the table is for.

### 4.3 Refuses to land (missing generator), hardest first

1. **Fields and their neighbourhood** (division rings, domains, local rings, and so the
   concrete objects ℚ, ℝ, ℂ, 𝔽_q, all number fields). They are not equational; forcing them in
   costs a junk axiom (G3) and the three known ways of paying it are all *different cells*
   (meadow, common meadow, wheel). The generator that was missing is **T4, fragment shift**;
   with it they land, but *outside the region where free constructions exist*. For a crystal
   target this is the most consequential fact in the region: the base object of linear algebra
   sits one fragment away from the root, and everything built on it inherits the asymmetry.
   This repo's own `field.rs` is a live instance: it keeps `mul(a, mulinv(a)) = one` for all
   `a` alongside `mul(zero, a) = zero`, which for `a = zero` gives `zero = one`, so the theory
   has only the trivial model **[checked: crates/motif/src/theories/field.rs:63-71, 84-93;
   derived]**. The comment says "meadow convention" but the meadow axiom is
   `x·x·x⁻¹ = x`, not `x·x⁻¹ = 1`. Left as-is here; flagged, not fixed.
2. **The exceptional series** (§2.6): refuses the translation lattice, accepts the magic
   square. The missing generator is something like **doubling** (Cayley–Dickson), which is a
   scaling (apply `A` to itself) with *finite range*. Whether a finite-range scaling is a new
   kind of move or a scaling that hits a wall, I can't tell from inside the region.
3. **Algebraic closure, splitting fields, injective hulls, free resolutions as objects.**
   Unique up to *non-unique* isomorphism: they are torsors, not functors **[std]**. They land
   on an edge only after quotienting by the torsor (which is what Galois theory / the derived
   category do). The one-way vocabulary assumed one-way *functors*; these are one-way
   *anafunctors*. Not a missing generator, a missing edge-type.
4. **Characteristic, dimension, rank, order of a group: invariants.** ℕ-valued or
   cardinal-valued functions on cells. They are not cells and not edges; they are the
   *coordinates* the table should be indexed by (characteristic is where a cell's copy of the
   number tower's origin lands; dimension is the G2 torsor's size). The table lacks a
   "coordinate" notion distinct from "generator".
5. **`Top`** (not `CompHaus`, not locales): not monadic over `Set`, so genuinely not
   algebraic **[std]**. Correctly refuses; belongs to another region's root.

---

## 5. Cross-check against mathlib

Only the points that bear on the shape above; the eight study files have the rest.

- **The fragment axis predicts mathlib's `Field` design exactly.** `GroupWithZero` carries
  `inv_zero : 0⁻¹ = 0` *as an axiom*, `Nontrivial` is baked in, `ratCast` fails to be a ring
  hom in characteristic `p` because of it **[checked: mathlib-study/algebra.md §2]**. Every one
  of those is the cost of G3 applied to a coherent cell, and the "Field has no free
  construction" fact is why there is no `Field.free` anywhere while `FreeGroup`,
  `FreeAlgebra`, `TensorAlgebra` all exist **[checked: grep]**.
- **The R1 rows are implemented four times with no bridges** (`Opposite`, `MulOpposite`,
  `OrderDual`, `to_dual`) **[checked: mathlib-study/axes.md §1.2]**; consistent with "one
  reflection, conjugated by scaling" being *true* and *unbuilt*.
- **`to_additive` is R3 on a signature with one operation, i.e. trivial.** The additive /
  multiplicative split is a renaming, and mathlib proves so (`GrpCat ≌ AddGrpCat` via the
  identity) **[checked: axes.md §0]**. The real content nearby is the two-operation grid §3.3,
  which is why the tactic dies the moment `+` and `·` share a type.
- **The Lie / Jordan eigen-cells are both there, and the +1 one is built like `Opposite`.**
  `LieRing` (70 files), `IsJordan` (`Algebra/Jordan/Basic.lean`), and `SymAlg α` in
  `Algebra/Symmetrized.lean`, which is `a ∘ b = ½(ab + ba)` as a type synonym whose header
  says the approach "is inspired by `Mathlib/Algebra/Opposites.lean`" **[checked: grep +
  file header]**. So mathlib independently arrived at "the Jordan product is the op reflection
  seen through a synonym", which is the §2.1 eigen-cell claim in code form.
- **The coalgebra row**: `Coalgebra`, `Bialgebra`, `HopfAlgebra` each exist as one class
  **[checked]**, no comodules found by name **[checked: 0 files]**. The R1-at-ambient-level row
  exists as three points and no API, which matches "free reflection, no witness".
- **Shell-0 arity 3**: `AddTorsor` is present (100 files); the multiplicative torsor and the
  heap as a ternary structure are absent (0 files for `Heap`) **[checked: grep]**. The row is
  populated on one side of the `to_additive` renaming only, i.e. a library gap that the R3
  point above says the tactic cannot fill.
- **No free field, no near-ring, no quasigroup/loop, no meadow, no medial magma, no Schur
  functor, no Koszul duality** (0 files each; `Koszul` occurs 3 times, none a duality)
  **[checked: grep with alternation re-run]**. The `Free.*Field` hits are splitting fields and
  cyclotomic fields, not a free construction, consistent with §2.4 G1.

---

## 6. Open questions

- Is T4 (fragment shift) really a translation, or a change of region? It has the uniform-step
  property but the landing cells lose the free construction, which no other translation does.
- Are R4's parameters (`D`, scaling level) enough to produce Galois and Spec, where `D` is a
  family? If not, R4 is two generators.
- Is "finite-range scaling" (Cayley–Dickson) a seventh kind of move or a scaling that
  terminates? The magic square suggests the exceptional objects have *their own* small
  lattice, which would make them a second crystal grain rather than a defect in this one.
- The claim that all one-way directions are `Free ⊣ Forget` at some scaling level (§2.4)
  is the strongest unification proposed here and the least checked.
- The §3.2 enumeration is by hand. It should be mechanical, and this crate is one step from
  doing it.
