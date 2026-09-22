# seed: foundations, logic, type theory, set theory

Status: everything here is **speculation** unless a line says `[grounded: ...]` with a source. Derived from scratch; `mathlib-study/axes.md` was only consulted afterwards for cross-reference (see §6).

The crystal vocabulary used: point group (reflections), translations, scalings, glides, plus two kinds I needed and could not fit into those (§2.4, §2.6).

---

## 1. Root

### 1.1 The root is the turnstile

The smallest seed this region grows from is the **sequent / judgment**

    Γ ⊢ A

read as a *directed relation between a left thing and a right thing*, with exactly two laws: reflexivity (`A ⊢ A`, the identity axiom) and transitivity (cut). Nothing else is primitive. Every connective, quantifier, type former, universe, and set-theoretic notion below is obtained by applying a move to this.

`[grounded: Lambek–Scott, Introduction to Higher Order Categorical Logic; Curry–Howard–Lambek]` A consequence relation with identity + cut *is* a category (objects = formulas/contexts, arrows = derivations). Thin case (at most one arrow) = preorder = propositional logic. So:

- **Same root as category theory**: literally, `⊢` with id + cut is an arrow with id + composition. I claim identity, not analogy.
- **Same root as order theory**, at h-level -1 (thin): `≤` is `⊢` with proof irrelevance.
- **Same root as algebra**, at one object: a monoid is `⊢` with a single formula (Lambek: a monoid is a one-object category).

Speculation: if every region turns out to be "arrow", then the regions differ by *which moves are dominant*, not by root. Foundations is the region where the **scaling move (§2.3, internalization)** is the main generator; algebra and order mostly live inside one fixed universe and rarely scale.

### 1.2 Why not "membership", "judgment", or "adjunction" as root

- **`∈` (set theory)**: `x ∈ A` is the *internalized* form of `x : A` (see cell S1.c in §2.3). Taking `∈` as root makes set theory look primitive when it is one scaling step from the turnstile. The evidence that `∈` is derived rather than primitive: structural set theory (ETCS, `[grounded: Lawvere 1964]`) reconstructs it from arrows.
- **"judgment" (Martin-Löf)**: a judgment is `Γ ⊢ J` for one of five forms `J` (ctx, type, term, type-eq, term-eq). The five forms are not five roots; each is the turnstile applied at a different level of the scaling tower (§2.3). So "judgment" is the root plus a choice of level.
- **"adjunction" (Lawvere)**: adjunction is not the root, it is the **universal move-kind** (§2.7). Every move in the first shell is an adjunction with some special property. Making it the root confuses the seed with the operations on the seed.

### 1.3 Distinguishing feature of this region: the root reflects into itself

The turnstile can be applied *to itself*: "`Γ ⊢ A` is derivable" is itself a thing you can put to the right of a turnstile. No other region has its root be about its own root. This is why foundations has paradoxes and nobody else does (§2.3, the strictness law).

---

## 2. First shell, exhaustive

Every move I could find that applies to the root once. Grouped by move-kind. For each kind I say what its *square* does, because that is what actually distinguishes the kinds (§2.7).

### 2.1 Reflections (square = identity)

**R1. Swap sides** (`Γ ⊢ A` ↦ `A ⊢ Γ`; op).

This is the *only* external reflection I can find. Everything below is one instance of it.

| applied to | left cell | right cell | status |
|---|---|---|---|
| sequent rules | left rules / elimination | right rules / introduction | filled `[grounded: Gentzen]` |
| adjoints of weakening | ∃ / Σ | ∀ / Π | filled `[grounded: Lawvere, Adjointness in Foundations]` |
| adjoints of diagonal on Prop | ∨ | ∧ | filled |
| adjoints of `Prop → 1` | ⊥ | ⊤ | filled |
| adjoint of `A ∧ -` / `A ∨ -` | co-implication `A \ B` | implication `A → B` | **filled but marginal**: bi-intuitionistic logic (Rauszer); mathlib `CoheytingAlgebra`, `Order/Heyting/Basic.lean` |
| endofunctor fixed points | initial algebra / inductive / data | final coalgebra / coinductive / codata | filled |
| evaluation order | call-by-value | call-by-name | filled `[grounded: Curien–Herbelin, Wadler dual calculus]` |
| polarity | positive | negative | filled `[grounded: Andreoli, focusing]` |
| set theory as a whole | well-founded sets = initial algebra of P | hypersets = final coalgebra of P | filled `[grounded: Aczel AFA; Barr]`; intermediate mixed-fixpoint variants thinly filled (Boffa, Scott, Finsler) |
| the category Set | Set | CABA (complete atomic Boolean algebras) | filled `[grounded: Stone/Lindenbaum–Tarski]` |
| modality (idempotent monad on types) | reflective / ○ | coreflective / ♭ | filled `[grounded: cohesive HoTT, Shulman]` |
| paracomplete vs paraconsistent | intuitionistic (no EM) | dual-intuitionistic (no non-contradiction) | filled `[grounded: Brunner–Carnielli]` |
| identity type | Id (left adjoint to diagonal, Lawvere) | right adjoint to diagonal, `Π_Δ` | filled but **degenerate**: `Π_Δ(X)(a,b) = X(a) if a=b else 1`, i.e. definable as `a = b → X a`. A correctly boring cell, not an empty one. |

**Negation is not a second reflection.** `¬A = A → ⊥` is what you get when you *internalize* R1 (§2.3): the negation rules in LK literally move a formula across the turnstile. De Morgan is the statement "internal swap commutes with external swap". Speculation, but it explains why negation is involutive exactly in the phases where the swap is unbroken (§4.1).

**Point group grows with level.** Speculation with grounding: a 2-category has *two* independent reflections (op, co), an n-category has (Z2)^n `[grounded: standard]`. Since higher h-levels/categorification are one scaling step each (§2.3), the point group at level n is (Z2)^n. Prediction: directed type theory at 2-directedness has a duality no current system names (the "co" of types, reversing 2-cells). Level-1 "op on types" exists (North; Riehl–Shulman), level-2 does not, so far as I know.

### 2.2 Translations (square = a new element; free)

**T1. Context extension** `Γ ↦ Γ, A`. The most basic translation. Its inverse is weakening (projection); contraction is "shift by a copy". So the structural rules W and C are exactly the statement that contexts form a *free commutative monoid*, i.e. that translations act freely. Linear logic removes W and C: **no free translations on contexts**. Speculation: linear logic is the quasicrystal phase of this region (ordered, no translation group). See §4.1.

**T2. Universe / order-of-logic / consistency-strength tower.** `U₀ : U₁ : U₂ …`; propositional → first-order → second-order → HOL; PRA < PA < ACA₀ < … < ZFC < ZFC+inaccessible < …. I claim these are *one* axis at three resolutions. `[grounded: Grothendieck universe = inaccessible cardinal; HOL = simple type theory = ω universes]`. Generated by iterating scaling S1.b (§2.3).

**T3. h-level / truncation-level tower.** contractible (-2) → Prop (-1) → Set (0) → Groupoid (1) → … → ∞-groupoid. Generated by iterating S1.e. Bounded below at -2: **the crystal has a boundary here**, nothing is "less than contractible".

**T4. Quantifier alternation.** Σ₁ → Π₁ → Σ₂ → …. This is a **glide**, not a plain translation: each step is swap (R1 on the outer quantifier) *plus* a shift (one more quantifier, T1). Its square is translation by 2 (Σₙ → Σₙ₊₁), and neither half is a symmetry of the hierarchy alone. Filled many times: arithmetical hierarchy, analytical hierarchy, polynomial hierarchy (`[grounded: Fagin, descriptive complexity]`), Borel hierarchy. This is the one genuine glide I found.

**Not translations, though they look like it: axiom toggles.** Adding EM, AC, funext, propext, UIP, univalence, impredicativity is a step of length 1 that hits a wall. These form a finite hypercube of phases, not a lattice. Worse, between "no EM" and "EM" there is a *continuum* of intermediate logics `[grounded: Jankov, continuum many superintuitionistic logics]`. So that edge of the cube is dense, not a single step. **Flag: this sub-region is amorphous, not crystalline.** Same for modal logics above K.

### 2.3 Scalings (square = a strict copy inside itself)

**S1. Internalize a judgment form as a type/term former.** The root applied to itself. There is exactly one such move; it has a sub-cell per judgment form:

| judgment form | internalizes to | status | reflecting it back (forcing the copy to be exact) gives |
|---|---|---|---|
| a. `Γ ctx` | Σ-types / telescopes / records | filled | (nothing bad) |
| b. `Γ ⊢ A type` | universe `A : U` | filled | `U : U`: Girard's paradox |
| c. `Γ ⊢ a : A` | membership proposition / member type `a ∈ A` | **filled in set theory and Nuprl, EMPTY in MLTT / Coq / Lean / Agda** | Russell (in the set-theoretic phase) |
| d. `Γ ⊢ A ≡ B` | `A = B` in `U`; univalence says this is `A ≃ B` | filled | (UA vs UIP fork, §5.1) |
| e. `Γ ⊢ a ≡ b : A` | identity type `Id_A(a,b)` | filled | equality reflection (ETT): undecidable typechecking |
| f. `Γ ⊢ J` is derivable | `Prov(⌜J⌝)`; LF's judgments-as-types | filled `[grounded: Gödel; Harper–Honsell–Plotkin]` | Löb / Tarski: full reflection inconsistent |
| g. substitution | explicit substitutions; internal CwF; 2LTT | filled | |
| h. the whole theory | type theory in type theory (QIIT syntax) | filled `[grounded: Altenkirch–Kaposi]` | Gödel 2: no internal model of itself |
| i. the model relation `M ⊨ T` | inner models, `V_κ ≺ V`, reflection principles | filled (set theory) | large-cardinal strength; "V has a model of V" is Gödel 2 again |

**The strictness law (speculation, but the grounding is strong):** every internalization is an injective, non-surjective self-embedding, and forcing surjectivity ("reflect back") yields a paradox or an undecidability. All the entries in the last column are instances of one theorem `[grounded: Lawvere's fixed-point theorem; Yanofsky, "A universal approach to self-referential paradoxes"]`. Crystallographically: the structure is self-similar but never self-identical; the scaling has no finite fixed point.

**The one exception to the strictness law**: impredicative Prop. `∀ (P : Prop), …` lands in Prop, i.e. the universe *is* closed under quantification over itself, and this is consistent `[grounded: System F / CoC consistency]`. Speculation: reflecting back is safe exactly on the **collapsed sublattice** (the image of the truncation modality, §2.4), because truncation kills the diagonal that Lawvere's theorem needs. That would make "impredicativity is fine for Prop, fatal for Type" a *structural* fact rather than a coincidence.

**Iterating S1 generates the translation towers.** Iterate at (b) → T2; at (e) → T3; at (f)/(i) → the consistency-strength / reflection-principle tower, which I claimed is T2 again. Categorification ("replace an equation by a structure") is S1 at (e). So there is one scaling, and the translations T2, T3 are its orbits.

### 2.4 Modalities / collapses (square = itself; idempotent)

A kind the given vocabulary lacks. Point groups have no idempotents, but this region is full of them.

**M. Nucleus / idempotent monadic modality.** `[grounded: Lawvere–Tierney topologies j : Ω → Ω are exactly the idempotent nuclei on Prop; HoTT modalities (Rijke–Shulman–Spitters) are the higher version]`. Instances:

| instance | collapses onto |
|---|---|
| propositional truncation `‖·‖₋₁` | Prop (data → Prop) |
| set truncation `‖·‖₀` / UIP / extensionality axiom of set theory | Set |
| `¬¬` (Gödel–Gentzen, Glivenko) | classical logic inside intuitionistic |
| deductive closure = `Mod ∘ Th` | complete theories (completeness theorem = "these two closures coincide") |
| sheafification / forcing / Kripke–Joyal | the forcing extension. **Forcing is a modality.** `[grounded: topos theory]` |
| equality reflection | extensional TT |
| erasure / extraction | the computational content |
| `!` / `?` exponentials | (coreflective, so the R1-swap of a modality) the phase with structural rules |

Truncation levels: the reflectors `‖·‖ₙ` are the projections back down T3. So T3 is a translation *with a projection at every step but no inverse*: you can always collapse, never un-collapse. That is the shape of {{user}}'s "data ↔ Prop" one-way direction.

### 2.5 Lossy reflections (square = a modality)

The glide analogue for the non-translation case: a move that is not a symmetry, whose square is a *collapse* rather than a shift.

**L. Contravariant adjunction / Galois connection.** `[grounded: any Galois connection restricts to an isomorphism on its closed elements]` Instances:

| instance | square | becomes a true reflection on |
|---|---|---|
| intuitionistic `¬` | `¬¬` | the `¬¬`-stable propositions, which form a Boolean algebra (classical logic) |
| `Th ⊣ Mod` (syntax/semantics) | deductive closure | complete theories / elementary classes |
| `Spec ⊣ Clopen`, Stone | (closure) | Boolean algebras ↔ Stone spaces |
| linear `(·)^⊥` | identity | everything: in linear logic it is already a true reflection |

Speculation with reach: the "dualities" listed in the shared vocabulary (Stone, Galois, Fourier, Langlands) are all of this kind, and each is a true point-group reflection *only on a sublattice* (the Galois-closed objects). Classical logic is the sublattice on which `¬` is a reflection. This would be the same story in every region.

**Glide proper** (reflection + half-shift): besides T4, Girard's decomposition `A → B = !A ⊸ B` reads as: intuitionistic implication is a point-group-symmetric move (`⊸`, involutive negation) composed with a modality shift (`!`). Neither half is a symmetry of intuitionistic logic; the composite is its defining connective.

### 2.6 Base changes (not moves: the same crystal seen from a different origin)

Interpretations of one theory into another that preserve the shape: Kripke models, Kleene realizability, Dialectica, double-negation translation (as a *translation of theories*, distinct from `¬¬` as a modality), forcing (ditto), the syntactic category. Crystallographically these are origin shifts: they change coordinates, not the space group. This is what `motif`'s `Translation` (symbol renaming) does at the algebraic level.

### 2.7 One taxonomy for all of the above (speculation)

Every move in §2.1 through §2.5 is an adjunction `F ⊣ G` `[grounded: Lawvere, Adjointness in Foundations, for the connectives; the rest is my classification]`. The kinds are distinguished by what the monad `GF` is:

| `GF` is | kind | examples |
|---|---|---|
| identity (an equivalence) | reflection | R1 |
| free / polynomial (not idempotent, no fixed point) | translation | T1 (free commutative monoid on contexts), "add a point" (Maybe / lifting) |
| a strict self-embedding | scaling | S1 |
| idempotent | modality | M |
| contravariant, idempotent | lossy reflection | L |

The four "one-way directions we can't place" in the shared vocabulary all land here:
- data ↔ Prop: modality (truncation) ⊣ inclusion.
- forgetting: the right adjoint `G` of a free construction; the direction that has no inverse.
- adjoint completion: the left adjoint `F` of the same.
- totalization with junk: `partial ⊣ total` via the lifting / Maybe monad, which is *free* not idempotent (`Maybe (Maybe A) ≠ Maybe A`), so it is a translation by one point, not a collapse.

If this holds, "one-way direction" is not a fifth kind; it is what any adjunction looks like when you only look at its unit.

---

## 3. Sanity check: what lands where

### 3.1 Landings that came out clean

- **All first-order connectives and quantifiers**: R1 applied to the adjoints of the four structural maps (terminal, weakening, diagonal, exchange). Exchange is an iso so its adjoints are itself: correctly empty cells. `[grounded: Lawvere]`
- **Co-Heyting subtraction**: the grid demanded it, mainstream logic barely names it, mathlib has it. This is the periodic-table evidence standard working once.
- **Modal logics**: `◇ = ∃_R`, `□ = ∀_R`: the weakening-adjoint cells with weakening replaced by an arbitrary relation `R`. Temporal, deontic, epistemic are the same cell with different `R`. S4's `□` is a coreflective modality (M under R1).
- **Choice**: `(∀x ∃y R) → ∃f ∀x R(x, f x)` with truncated `∃` says "`‖·‖` commutes with `Π`" `[grounded: HoTT book §3.8]`. Choice is a statement about a modality commuting with a connective; so is Markov's principle, so is EM-for-Σ. Speculation: *every* classical/constructive axiom is "modality X commutes with connective Y".
- **Powerset**: `P(A) = A → Ω`, i.e. S1.c-phase membership plus `→`.
- **Computation / cut elimination / β-reduction**: the *directed* (R1-broken) form of the identity move. `≡` is the symmetric closure of `→β`; confluence says the symmetry is recoverable `[grounded: Church–Rosser]`. Directed type theory is this cell taken seriously.
- **Arithmetical / analytical / polynomial hierarchies, Borel hierarchy**: the glide T4.
- **Reverse mathematics' big five, large cardinals, ordinal analysis**: T2. The fact that consistency strength is empirically *linearly ordered* is the crystalline evidence for this region; it is also unexplained `[grounded: open problem, Steel/Koellner discussions]`.
- **Model theory**: L (Th ⊣ Mod). Completeness = the two closures coincide. Compactness = Stone-space topology on the closed elements. Löwenheim–Skolem = the T2 translation acts trivially on first-order syntax; categoricity theorems = the exceptions.
- **Anti-foundation**: R1 on the cumulative hierarchy.
- **Structural rules**: the 3-cube W × C × E of substructural logics `[grounded: Restall]`. All 8 cells named: LL, affine, relevant, intuitionistic; Lambek (no E) and its affine/relevant variants. Cells without exchange but with W or C are thinly populated.
- **Impredicativity**: the exception to the strictness law on the collapsed sublattice (§2.3).

### 3.2 Empty cells (predictions)

Ranked by how sure I am the cell is real *and* empty.

1. **Membership type in intensional type theory** (S1.c). Lean/Coq/Agda have no proposition or type "`t : T`". Set theory has it as `∈`; Nuprl has it as a member type, but only extensionally. Prediction: an intensional type former internalizing typing, with its own intro/elim and its own strictness-law paradox when reflected back. Confidence the cell is empty: high. Confidence it is *fillable* consistently: unknown; the cell may be empty for the same reason `U : U` is.
2. **Non-commutative (no-exchange) dependent type theory.** Substructural cube × dependency: linear DTT is filled (QTT, Atkey; McBride), relevant DTT thinly, ordered DTT I cannot find. Confidence: medium-high.
3. **2-directed type theory with the "co" duality** (§2.1, point-group growth). Confidence the cell is real: medium; the (Z2)^n law is standard for n-categories, the transfer to type theory is my speculation.
4. **Dependent co-implication.** The R1 image of `Π ⊣ weakening` is `Σ` (filled). The R1 image of `→ ⊣ ∧` is `\ ⊣ ∨` (filled, co-Heyting). The *dependent* version of `\` has no name I know. Confidence: low; I am not sure the cell is well-formed, because dependent `∨` is already `‖Σ‖`.
5. **Mixed-fixpoint set theories** between well-founded and AFA: thinly filled (Boffa, Scott, Finsler-Aczel), which suggests the cell is real and mostly unexplored rather than empty.

### 3.3 Refuses to land (missing generator, or no single crystal)

Ranked by how hard the refusal is.

1. **Polymorphs: incompatible consistent extensions.** UA vs UIP; CH vs ¬CH; AC vs AD; V=L vs measurables; EM vs Brouwer's continuity principle; EM vs Church's thesis. Each pair: same generators, two consistent structures. Crystallography has a word for this, polymorphism (diamond/graphite), and it means **the composition does not determine the crystal**. The independence phenomenon is not a cell and not a move; it is a *fork in the crystal itself*. The missing generator would be "which model of the metatheory", and there may be no such generator by construction (that is what independence means). This is the hardest refusal and it attacks the premise "one crystal" directly. The honest version of the project may be "a family of crystals, one per polymorph, related by base changes (§2.6) that do not preserve everything".
2. **Translations have no inverses and are ordinal-indexed.** T2 and T3 go one way; the index set of T2 is the ordinals (well-ordered, not a group). Crystals and quasicrystals both have translation *groups*. A structure with a translation *monoid* that is well-ordered is neither; it is more like a growth process with an outward direction. This is not a missing generator; it is a missing *kind of structure* in the crystal vocabulary.
3. **Resource bounds.** Complexity classes land on T4 via descriptive complexity, but *time and space themselves* (P vs NP as a question about steps) have no cell. The crystal is static; cost is dynamical. Turing degrees are a wild upper semilattice, not a lattice `[grounded: Kleene–Post]`, so even "computational strength" refuses to be an axis the way consistency strength is.
4. **The truth-value object / enrichment base is a parameter, not a move.** Boolean, Heyting, MV-algebra (fuzzy), quantale, orthomodular lattice (quantum logic), [0,∞] (Lawvere metric spaces). Changing it changes every cell but is not itself a move from any cell. Crystallographically: composition / lattice constant. Quantum logic is worth a flag on its own: involutive negation (point group intact), non-distributive ∧ (a translation-like law broken). Speculation only.
5. **Finitism / ultrafinitism / predicativism**: boundaries on T2 placed below where the crystal seems to want to go. Not refusals; boundaries. Listed because a crystal with a boundary at ω (or below) is a very different object from one without.

---

## 4. Phases (speculation, but I think this is the useful picture)

The moves above do not all coexist. Which ones are symmetries depends on the phase:

### 4.1 Three phases of the root

| phase | R1 (swap) | negation | T1 translations (W, C) | what you call it |
|---|---|---|---|---|
| multi-conclusion, no W/C | unbroken | involutive `(·)^⊥` | none | linear logic: full point group, no translation group. **Quasicrystal-like.** |
| multi-conclusion, W + C | unbroken | involutive `¬` | free | classical logic: full point group and free translations. **The crystal proper.** |
| single-conclusion, W + C | broken (only one formula on the right) | lossy (`¬¬ ≠ id`) | free | intuitionistic logic: chiral phase, mirror symmetry lost, recovered on the `¬¬`-closed sublattice |

`[grounded: LK vs LJ differ exactly by the single-succedent restriction; Girard 1987 for the linear decomposition]` The crystal reading of intuitionism as *chirality* (loss of a mirror) is my speculation and I like it more than I trust it.

### 4.2 Set theory vs type theory is one cell

The two foundations differ on exactly one entry of §2.3: whether S1.c (`a : A` internalized to a proposition) is filled. Everything else (universes = inaccessibles, Id = equality, Σ = pairing, powerset = `→ Ω`) lines up. Speculation, but it is a sharp and checkable claim: **material set theory = the phase where typing is a proposition.**

---

## 5. Counts

First shell from the root, distinct move-kinds: **5** (reflection, translation, scaling, modality, lossy reflection), with **glide** as a composite (T4, Girard's `!A ⊸ B`) and **base change** as a non-move.

Distinct generators inside those kinds, applied once to the root:
- R1 swap: 1
- translations: T1 context extension, T2 universe tower, T3 h-level tower, T4 alternation glide: 4 (of which T2, T3 are orbits of S1, so arguably 2 independent + 1 glide)
- scaling S1: 1 generator, 9 sub-cells (a through i)
- modality M: 1 kind, ~8 named instances; the generators of the lattice of modalities are not clear to me
- lossy reflection L: 1 kind, ~4 named instances

So a defensible answer to "how many moves in the first shell" is **7 independent generators** (R1, T1, T4, S1, M, L, plus the axiom-toggle hypercube counted as one because it is a finite set of binary switches, not a translation), producing the roughly 60 named cells in the tables above. The axiom toggles are the least crystalline part (§2.2, continuum of intermediate logics).

---

## 6. Cross-reference with `mathlib-study/axes.md` (read after deriving)

axes.md concluded "2 reflections (op, sign) + 7 one-way gradients". Comparison:
- **op**: same as R1. Agreed.
- **sign**: I do not find a sign reflection in this region. Negation is R1 internalized, not a second generator. Sign may be real in algebra and simply absent here.
- **the 7 gradients** (truncation, totalization, presentation, locality, forgetting, separation, adjoint completion): all fit §2.7 as adjunctions classified by their monad. Truncation and separation are modalities (idempotent). Totalization is free (Maybe). Forgetting / adjoint completion are the two halves of one adjunction. Locality (along a site) is base change §2.6 plus sheafification, which is a modality. Presentation (stored ↔ derived) I did not derive at all; from this region it looks like a base change with no structural content, but I have not checked.
- What axes.md has no place for and this derivation needs: **scaling S1 and its strictness law**, **the glide T4**, **polymorphs**, and **ordinal-indexed inverse-less translations**. The first of these is the whole character of the region; a catalogue without it will always look too thin here, which matches the shared feeling that 2+7 was too thin.

---

## 7. Where I am least sure

- That negation is R1 internalized rather than an independent reflection (§2.1). Test: in a setting with R1 but without S1 (a bare category with no internal hom) there should be no negation. That seems right but I have not tried to break it.
- That T2 (universes) and the consistency-strength hierarchy are one axis at different resolutions. The universe/inaccessible identification is standard; extending it to the whole reverse-math / large-cardinal tower is my extrapolation.
- That impredicativity is "strictness law is safe on the collapsed sublattice" (§2.3) rather than a coincidence.
- The (Z2)^n point-group growth transferring from n-categories to n-directed type theory.
- The polymorph diagnosis (§3.3.1). It may be that a finer generator exists that decides these forks and I simply do not see it; large-cardinal axioms *do* decide many independent statements below them (projective determinacy from Woodin cardinals `[grounded: Martin–Steel]`), which suggests T2 sometimes swallows polymorphs at higher levels. CH resisting this is the counterexample that keeps the refusal alive.
