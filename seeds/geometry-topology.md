# seed: geometry + topology

Region: point-set topology, algebraic topology, differential geometry, algebraic geometry,
homotopy theory. Scope of this file: roots, the exhaustive *first* shell of moves, and a
sanity check of that shell against known math.

**Speculation policy.** Every named theorem or construction below is standard math and is
cited (nLab / a paper / mathlib) when I lean on it. **Everything about how they arrange
into roots, moves, cells, and what is "empty" or "refuses to land" is my synthesis and is
speculation unless it says otherwise.** Sections §1, §2, §3 headings are marked
`[speculation]` as a whole; inside them, individual facts that are settled math are marked
`[fact]`. mathlib file counts are from `langlands/.lake/packages/mathlib` at `520045ab14`,
counted by `grep -rlw <name> Mathlib`, so they are word-match approximations.

I read `mathlib-study/topology.md` and `mathlib-study/axes.md` first, then derived below
from scratch. Where I land on the same thing as `axes.md` I say so; where I disagree I say
so. I did not read the other six study files.

---

## 0. The shape of the answer, up front

- **Two roots, not one**, and they meet at exactly one seam: the topological space. §1.
  - Root A: *space = presheaf on a category of probes, with a chosen class of maps made
    invertible.* Grows point-set (weakly), sheaf theory, algebraic geometry, differential
    geometry, homotopy theory, algebraic topology.
  - Root B: *space = a category enriched in a quantale, relative to a monad.* Grows orders,
    metrics, uniformities, closure spaces, matroids/convex geometries, approach spaces, and
    topological spaces again (Barr).
  - Both roots are "an arrow plus one more ingredient": A adds *locality/localization*, B adds
    *valuation in a lattice*. So the region is consistent with a universal root of "arrow /
    adjunction" but does not by itself prove it.
- **The first shell from root A has 6 reflections, 8 translations, 5 scalings, 5 one-way
  directions, and needs 1 new move kind** (localization: invert a class of maps), which then
  turns out to absorb 4 of the directions/translations. §2.
- **The most interesting empty cell**: the 2D grid of root B (monad × quantale) is already
  in print with empty cells (Hofmann–Seal–Tholen); and on the root-A side, the locale
  twin of "Hausdorff" is a cell with 4+ competing occupants, i.e. undetermined. §3.3.
- **The most interesting refuses-to-land**: the *arithmetic direction* (Tate twist /
  Frobenius weight). It is a free ℤ-translation in the algebraic column that the
  topological column sees only folded up as Bott periodicity (period 2). The topological
  crystal looks like a projection of a higher-dimensional one along that axis. §3.4. The
  runner-up is noncommutative geometry, whose probe-side mirror cell is *provably* empty
  (Reyes 2012). §3.4.

---

## 1. Roots `[speculation]`

### 1.1 Candidates I considered and why each fails alone

| candidate root | grows | fails to grow | verdict |
|---|---|---|---|
| open sets / neighbourhood filters ("nearness") | point-set, uniform, metric towers | homotopy theory (forgets nearly all of it), AG's structure sheaf, stacks | sub-root of root B |
| frame/locale (opens as primitive, points derived) | pointless topology, Stone duality | anything with a point-side that is not spatial; homotopy | root A on the *function* side with test object = Sierpiński |
| ∞-groupoid (homotopy hypothesis) | homotopy theory, algebraic topology | geometry: everything geometric is ∞-groupoids *plus cohesion* | the image of a one-way move (shape Π) out of root A |
| ring of functions (Gelfand / Grothendieck) | affine schemes, C*-algebras, C^∞-rings | non-affine anything; homotopy | root A reflected (P1 below) |
| sheaf on a site | AG, diff geom, condensed, ∞-stacks | point-set proper (`Top` is not a sheaf topos), metric | **root A, once "site" is generalized to "localized presheaves"** |
| quantale-enriched category / lax algebra | orders, metrics, topologies (Barr), closure spaces, approach spaces | AG, homotopy, sheaves | **root B** |
| Erlangen (geometry = group action, invariants) | Klein geometries, G-structures, Riemannian/symplectic/complex | topology, AG in general | a 3rd-shell composite of root A (tangent scaling + lifting + locality), §3.2 |
| closure operator (Kuratowski / Čech / matroid) | topologies, matroids, convex geometries, algebraic closure | homotopy, AG | root B cell family; and it *is* root A's second generator viewed internally (a Lawvere–Tierney topology is a closure operator on subobjects) `[fact]` |

### 1.2 Root A: localized presheaves on probes

**Data of the root:** a category `T` of *test objects* (probes), a class `W` of maps of
presheaves on `T` declared invertible, and a value category `V`. A space is an object of
`W⁻¹ PSh(T; V)` (Bousfield localization when `V` is homotopical; sheafification when `W` is
the covering sieves). The seed cell is the single hom-set `Hom(P, X)`: "how does probe `P`
map into space `X`".

**Why two generators (`T`, `W`) and not one.** `[fact]` each of these is literally
"presheaves on T, invert W":

| geometry | `T` | `W` |
|---|---|---|
| sequential / compactly generated / Δ-generated spaces | `ℕ∪{∞}` / compact Hausdorff / simplices+ℝⁿ | nothing (these are the concrete sheaves) |
| smooth sets, diffeological spaces | cartesian spaces `ℝⁿ`, smooth maps | open covers |
| schemes, algebraic spaces, stacks | affine schemes = `CRing^op` | Zariski / étale / fppf covers |
| condensed sets (2019) | profinite sets | finite jointly-surjective families |
| simplicial sets / ∞-groupoids | `Δ` | nothing / weak equivalences |
| motivic homotopy (Morel–Voevodsky) | smooth `k`-schemes | Nisnevich covers **and then** `𝔸¹ → pt` |
| synthetic differential geometry (Cahiers topos) | infinitesimally thickened cartesian spaces | open covers |
| factorization algebras (Ayala–Francis) | `n`-disks, **embeddings** only | Weiss covers |
| FI-modules, species, Γ-spaces | finite sets with injections / bijections / all maps | nothing |

The motivic row is the key one: it is *two* localizations of the same kind stacked, one
"geometric" (covers) and one "homotopical" (contract the line). That is what convinced me
the second generator is "localization" and not "coverage": coverage is one instance.

**Cohesion is derived, not root.** `[fact]` when `T` is locally connected the constant
presheaf functor `Disc : V → PSh(T)` extends to an adjoint string `Π ⊣ Disc ⊣ Γ ⊣ coDisc`
(Lawvere; Schreiber's *Differential cohomology in a cohesive ∞-topos*). `Γ` = underlying
points, `Π` = shape = homotopy type. So homotopy theory is the image of `Π`, point-set's
"underlying set" is `Γ`, and *both* are adjoint-completions of `Disc`. This adjoint string
is already the most crystal-looking derivation in the literature for this region: the same
adjoint-triple shape recurs at successive levels (`ℜ ⊣ ℑ ⊣ &` for differential cohesion),
which Lawvere/Schreiber call *Aufhebung*. Worth {{user}} reading directly rather than
through me; it may already be a partial answer to the whole project's question for this
region.

**Why `Top` is only a seam.** `[fact]` the category of all topological spaces is not a
presheaf or sheaf topos and is not cartesian closed. Its "convenient" subcategories
(compactly generated, sequential, Δ-generated) are exactly the ones that *are* determined
by probes from a small `T` (concrete sheaves on that `T`, up to the concreteness
condition). So root A reaches point-set only through those. The rest of point-set
(Sorgenfrey, long line, βℕ∖ℕ, all of Steen–Seebach) lives in root B.

### 1.3 Root B: (monad, quantale)-categories

**Data of the root:** a monad `𝕋` on `Set` (how you probe: single elements, subsets,
filters, ultrafilters, lists) and a quantale `𝒱` (how you measure: `2`, `[0,∞]` with `+`,
`[0,∞]` with `max`, distribution functions `Δ`). A space is a lax `(𝕋,𝒱)`-algebra
(Hofmann–Seal–Tholen, *Monoidal Topology*, 2014). The seed cell is `X(x, y) ∈ 𝒱`:
"how far is `x` from `y`".

`[fact]` the grid this produces:

| `𝕋` \ `𝒱` | `2` | `([0,∞], +)` | `([0,∞], max)` | `Δ` (probabilistic) |
|---|---|---|---|---|
| identity | preorders | (quasi-)metric spaces (Lawvere 1973) | ultrametric spaces | probabilistic metric spaces |
| ultrafilter `β` | **topological spaces** (Barr 1970) | approach spaces (Lowen) | non-archimedean approach spaces | probabilistic approach spaces (?) |
| powerset / filter | closure spaces | ? | ? | ? |
| list | multi-ordered sets | ? | ? | ? |

The `?` cells are ones I could not name from memory. **I did not check the book's own
tables for which of these it fills; {{user}} should, because this grid is the closest thing
to a literal periodic table this region already has in print.** Two features:

- `archimedean ↔ ultrametric` (axes.md §6.9 asked for this axis) is just the choice of
  tensor on `[0,∞]`: `+` vs `max`. A column, not an axis.
- `pseudo ↔ separated` (axes.md §5.6) is skeletality (`X(x,y)=X(y,x)=⊤ ⇒ x=y`), which is a
  localization at the isos. It is the same move kind as root A's `W`.

### 1.4 The seam, and whether the roots are one

`[fact]` `Top` is `(β, 2)-Cat` (Barr) **and** its convenient subcategories are concrete
sheaves on small sites (Dubuc; Baez–Hoffnung for diffeological). So topological spaces are
the one concept both roots reach.

`[speculation]` root B is root A with `T` = a single object (a point), `V` = a quantale, and
the monad `𝕋` supplying the probes that a one-object `T` cannot. Put differently: root A
puts the richness in the *probe category* and keeps `Hom` truth-valued; root B keeps one
probe and puts the richness in the *value* of `Hom`. Both are "an arrow, plus how you
quantify it": in A the quantification is *locality* (which maps to invert), in B it is
*valuation* (which lattice `Hom` lands in). If the project's universal root is
"arrow/adjunction", this is consistent; the region-specific generator is what you bolt onto
the arrow, and this region needs two different bolts.

I would not collapse A and B into one root yet. The evidence against collapsing: nothing in
root A produces a *number* (distance, curvature, volume, Hausdorff dimension) without
importing a line object, and nothing in root B produces a *sheaf* or a *homotopy type*. The
`(β,2)` cell is a coincidence of the two lattices, not a shared generator.

### 1.5 Same root as other regions?

- Root A reflected (P1 below) is *commutative algebra*: rings, C*-algebras, frames,
  Boolean algebras all arise as "functions out of a space" (Grothendieck, Gelfand, Stone).
  So I'd expect the algebra region's root to be reachable from mine by one reflection, at
  least for the commutative part. The noncommutative part is where the reflection breaks
  (§3.4).
- Root B's quantale is order + algebra (a monoid in sup-lattices). Its `(id, 2)` cell *is*
  the order region. So the order region should embed as root B's first row.
- Root A's `W` for `T = Δ`, `W = weak equivalences` is the category/foundations region's
  ∞-groupoids, and HoTT is root A run inside itself (S2 below). So category/foundations is
  reachable by a scaling.
- Measure: σ-additivity is the cosheaf condition for *countable disjoint* covers `[fact:
  that's what the axiom says]`, so measures sit in root A at (`T` = measurable spaces,
  `W` = countable disjoint covers, `V^op`) but that cell is thin (§3.3). I don't think
  measure is grown from my region; it borrows a coverage from it.

---

## 2. First shell from root A `[speculation]`

Notation: the root cell is `Sh_W(T; V)` seen from the probe side. Moves act on `T`, `W`,
`V`, on the side, or on the whole cell. Root B's first shell is sketched at the end (§2.6)
since its grid *is* its first shell.

### 2.1 Reflections (point group)

**P1. Side flip (Isbell/Yoneda op): probes ↔ functions.** `Hom(P, X) ↦ Hom(X, Q)`.
Presheaf ↔ copresheaf; space ↔ algebra of quantities.
`[fact]` lands on: sober spaces ↔ spatial frames; affine schemes ↔ commutative rings;
compact Hausdorff ↔ commutative C*-algebras (Gelfand); Stone spaces ↔ Boolean algebras;
compact abelian ↔ discrete abelian (Pontryagin); manifolds ↔ C^∞-rings; homology ↔
cohomology; homotopy groups (maps *from* spheres) ↔ cohomology (maps *to* `K(A,n)`,
Brown); finite spectra ↔ finite spectra (Spanier–Whitehead, self-dual).
Fixed points: self-dual objects (`ℝ`, finite abelian groups, S-W self-dual spectra).
This single reflection is the whole "witness" family of axes.md §2/§6.1, and I agree with
axes.md that this is where the content is: the reflection itself is free; each row above is
a theorem.
`[fact]` a *ringed space* is an object carrying both sides at once (probe side: the space;
function side: `𝒪_X`), with `W` applied to the values too ("locally ringed" = stalks
local). So AG's basic object is the graph of the P1 adjunction. Mirror cells that are empty:
§3.4 (noncommutative).

**P2. Complement: open ↔ closed.** `op` restricted to the subobject lattice. `[fact]` lands
on: interior ↔ closure; frame ↔ coframe; `Opens` ↔ `Closeds`; open subtopos ↔ closed
subtopos (a genuine bijection); open immersion ↔ closed immersion; Zariski open ↔ Zariski
closed; dense ↔ nowhere dense-complement; border ↔ coborder (only the second is in
mathlib, `topology.md` §2). Self-dual under P2: compact (finite subcover ↔ FIP), connected,
locally closed (`U ∩ Z ↦ Uᶜ ∪ Zᶜ`).
Where P2 is *not* a symmetry: on schemes, closed immersions carry data (an ideal sheaf,
many scheme structures on one closed set) and are affine; open immersions carry none and
are local isos. So on the underlying space P2 is a reflection; on the scheme it is at best
a glide (§2.5). Also note the conserved asymmetry: topology's native side is *open*
(neighbourhoods), AG's native side is *closed* (varieties as zero loci). The two subjects
sit on opposite sides of P2 by default.
Cheap predictions from P2: "union of an open and a closed set" (the P2-image of locally
closed, unnamed as far as I know); `border` (Hausdorff's, unnamed in mathlib).

**P3. Direction reversal: path/arrow reversal.** `[fact]` fixed locus = groupoids =
homotopy theory (every path is reversible). Off the fixed locus: directed spaces (Grandis),
`(∞,1)`-categories as directed homotopy types (Joyal, Lurie), quasi-metrics vs metrics in
root B, flows/dynamics. Also `[fact]` the Whitehead/Postnikov towers and homotopy
orbits/fixed points (`X_{hG}` vs `X^{hG}`) are P1 applied in the slot "shape of the
diagram", and the *defect* between them is Tate cohomology. Row status: §3.3 (directed
invariants are sparse).

**P4. Orientation / sign.** Orientation reversal of manifolds, sign on chains,
`deg ↦ −deg`. Non-orientable = no section of the P4 double cover. On its own it is a
reflection; it becomes load-bearing only composed with a shift (glide G1, §2.5).

**P5. Scale inversion: small ↔ large.** `[fact]` there is a whole mirror subject: uniform
structures ↔ coarse structures (Roe), uniformly continuous ↔ bornologous, compact ↔
bounded, covering dimension ↔ asymptotic dimension (Gromov), Čech cohomology ↔ coarse
cohomology, Cauchy completion ↔ Higson corona / Gromov boundary, local connectedness ↔
coarse connectedness. `[speculation]` this is not a primitive reflection but a composite:
*totalize* (one-point compactify) then *localize at the added point*: the large-scale
structure of `X` is the local structure of `X⁺` at `∞` (Freudenthal ends, boundaries at
infinity). If so it is a second glide (§2.5). mathlib: `Bornology` 150 files, `Coarse` 0.

**P6. Value-side op: sheaf ↔ cosheaf.** Independent of P1 (which flips `T`). `[fact]`
gives the four cells `{contra, co} × {V, V^op}`: sheaves; cosheaves (Borel–Moore homology,
Bredon, Curry's thesis); quantities (P1); and the fourth (covariant into `V^op`) I cannot
name. This is axes.md's `k = 2` remark instantiated: four cells, two well-populated, one
thin, one unnamed.

### 2.2 Translations (lattice directions)

**T1. Enlarge `W` (locality strength).** `[fact]` in AG the ladder is explicit: none ⊂
Zariski ⊂ Nisnevich ⊂ étale ⊂ smooth ⊂ syntomic ⊂ fppf ⊂ fpqc ⊂ canonical, plus h, cdh, rh,
eh, pro-étale, v, arc. In topology the analogous rungs are: disjoint covers only ⊂ finite
covers ⊂ countable covers ⊂ numerable covers (partitions of unity; paracompactness is the
statement that this rung equals the next) ⊂ all open covers. `[fact]` σ-additivity of a
measure is the countable-disjoint rung. Applying P2 to `W` gives *closed*-cover locality,
which in AG is the cdh family and in topology is CW/simplicial gluing (pushouts along
cofibrations). mathlib: `GrothendieckTopology` 126 files, `Nisnevich` 1, `fppf` 3.

**T2. Change `T` (which geometry).** Two sub-moves, because the *morphisms* of `T` matter
as much as its objects: `[fact]` `ℝⁿ` with smooth maps → smooth sets; `ℝⁿ` with open
embeddings → factorization algebras; finite sets with injections → FI-modules; with
bijections → species; with all maps → Γ-spaces. Sam–Snowden's *Gröbner methods for
representations of combinatorial categories* studies exactly the "finite sets with
which morphisms" block as a block. The row of named `T`s: points; `ℕ∪{∞}`; compact
Hausdorff; profinite (condensed, 2019); `Δ`; cubes; globes; opetopes; `ℝⁿ`; `n`-disks;
affine schemes over `ℤ`, `𝔽_p`, `ℤ_p`, a perfectoid base; formal disks; rigid/adic disks;
Berkovich; super-cartesian; log; derived (simplicial rings); spectral (`E_∞`-rings);
monoids (`𝔽₁`); semirings (tropical, Giansiracusa); o-minimal definable sets (tame). Thin
or empty entries: §3.3.

**T3. Regularity (the structure ladder).** homotopy type ← topological ← homology manifold
← PL ← Lipschitz ← quasiconformal ← `C¹` ← `C^k` ← `C^∞` ← real-analytic ←
complex-analytic ← algebraic. Each rung is a different `T` (or structure sheaf). `[fact]`
each step's fibre is a named classification problem: exotic spheres (Kervaire–Milnor),
Kirby–Siebenmann, `E8` manifold, Kodaira (non-algebraic complex surfaces), and GAGA is the
theorem that one step *is* invertible on projective objects. Thin rungs: §3.3.

**T4. Point-set property ladders (inside root B really, but they act on root A's seam).**
Separation `T₀ … T₆`; compactness (compact / locally compact / σ-compact / Lindelöf /
paracompact / …); countability (first / second / separable). `[fact]` these are Prop-cut
subcategories and Steen–Seebach's *Counterexamples in Topology* is literally the occupancy
table. Their P1 images on the locale side are where the trouble is: §3.3.

**T5. Dimension `n ↦ n+1`.** Suspension, cone, join, `× I`. `[fact]` translation is only
homogeneous in a *range*: Freudenthal (stable after `2n`), h-cobordism / surgery work for
`n ≥ 5`, `n = 4` and `n = 3` are exceptional, `n ≤ 2` degenerate. `[fact]` Bott periodicity
makes the K-theory column periodic with unit cell 2 (complex) / 8 (real). `[speculation]`
in crystal terms: dimension is a translation with *defects* at 3 and 4, and the K-theory
direction is a translation that has been folded to a finite orbit; see §3.4 for what
unfolds it. Also: "dimension" itself is a co-occupied cell (covering / small inductive /
large inductive / Hausdorff / Minkowski / asymptotic / Krull / cohomological), which agree
on nice spaces and split otherwise.

**T6. Truncation / connectivity `n ↦ n+1`.** `[fact]` Postnikov tower (kill above `n`) and
Whitehead tower (kill below `n`); `n`-connected / `n`-truncated is an orthogonal
factorization system; layers are `π_n`. **Data ↔ Prop is the bottom rung of this
ladder** `[fact]`: Prop = `(−1)`-truncated, Set = `0`-truncated, and mathlib's
`Finite α := ∃ n, Nonempty (α ≃ Fin n)` is literally the propositional truncation of
`Fintype`. So axes.md's "one-way direction 3 (truncation)" is placed: it is a translation
step in this region, one-way because `‖−‖_n` is a left adjoint with no right adjoint.

**T7. Genus / handles.** `[fact]` closed surfaces under connected sum form a commutative
monoid generated by `T` (torus) and `P` (projective plane) with the one relation
`3P = T + P` (Dyck). A two-generator lattice with a defect relation. Higher dimensions:
surgery theory is the same move without a clean lattice.

**T8. Height (chromatic).** Inside the fixed point of S4 below, `K(n)`-localization gives a
ladder `n = 0, 1, 2, …` (rational, K-theory, elliptic, …). Listed as a translation because
it is a one-step index; it only exists after a scaling has been applied.

### 2.3 Scalings (self-similarity)

**S1. Categorify `V`.** `Set → Grpd → 2Grpd → ∞Grpd`: sheaves → stacks (orbifolds,
moduli) → 2-stacks (gerbes) → ∞-stacks (Lurie, Toën–Vezzosi). Every rung filled.

**S2. Internalize (petit inside gros; do the region inside itself).** `[fact]` `Sh(X)` is
a topos, so root A can be run inside it: synthetic topology (Escardó), synthetic
differential geometry (Kock–Lawvere), synthetic homotopy theory (HoTT), synthetic algebraic
geometry (Cherubini–Coquand–Hutzler 2023). The slice `H/B` = spaces over `B` = parametrized
spaces is the same move (fundamental theorem of topos theory). The last one filled in
2023, i.e. this cell family is still filling.

**S3. Probe the probes: mapping spaces.** `Map(X, Y)`. `[fact]` `Top` is not closed under
this; the convenient categories (compactly generated, Δ-generated, diffeological, `sSet`)
are precisely the subcategories closed under S3. `[speculation]` "convenient category" =
"sub-lattice closed under the S3 scaling", which is a definition rather than a folk notion.
In root B the same move is Gromov–Hausdorff distance (a metric on the space of metric
spaces) and Wasserstein (on measures).

**S4. Loop / deloop, stabilize.** `Ω ⊣ B`, `Σ^∞ ⊣ Ω^∞`. `[fact]` spectra are the fixed
point of `Σ/Ω`; `E_n`-algebras are the `n`-fold intermediate; Bott periodicity is a finite
orbit. `[speculation]` six-functor formalisms and Verdier duality only close up after S4
(they live in derived/stable categories), so adjoint completion (G5) depends on this
scaling having been applied first.

**S5. Tangent / infinitesimal / calculus.** `TX`, `TTX`, jets, `ℑ` (infinitesimal shape),
crystals, D-modules; Goodwillie calculus = apply the *pattern* of calculus to functors on
spaces; embedding calculus = the same for `Emb(−, N)`. `[fact]` this is how knots land:
`Emb(M, N)` is a presheaf on opens of `M` and is polynomial (Goodwillie–Weiss).

### 2.4 One-way directions

**G1. Forgetting: but it branches.** `[fact]` a topological space has three inequivalent
coarsenings: `Γ` (points, forget topology), `Π` (shape, forget topology *and* points, keep
homotopy), `O` (opens, forget points). Cohesion `Π ⊣ Disc ⊣ Γ ⊣ coDisc` is the adjoint
completion of the first two, `O ⊣ pt` of the third. Each unit/counit-iso condition is a
named class: spatial, sober, discrete, codiscrete, concrete. So "forgetting" in this region
is a *fork of three*, not a direction. Further down: `Π` then `H_*` then Euler
characteristic / Betti numbers, each a further forget.

**G2. Truncation (data ↔ Prop).** Placed under T6. One derived consequence
`[speculation]`: "continuity is a Prop about a function" is possible exactly because `Γ`
is faithful (`Top` is concrete). In non-concrete geometries (stacks, non-spatial locales,
∞-groupoids) a map's structure cannot be split into underlying-function + Prop, so the
bundled/unbundled question that `topology.md` §3 found dissolves rather than resolves.

**G3. Totalization (add junk points).** `[fact]` compactifications: one-point, Stone–Čech,
Freudenthal, Bohr, Wallman, Higson, Gromov, Borel–Serre, Baily–Borel, Satake,
Deligne–Mumford, Fulton–MacPherson, projective closure, Nagata; completions: Cauchy,
formal/adic, henselian, profinite. The "junk choice" is which points and which topology on
them. `[fact]` adjoint completion picks a canonical one: `β` is the right adjoint, and
every Hausdorff compactification is a quotient of `βX`. `[fact]` properness = valuative
criterion = "no junk needed". This is the one gradient where axes.md's "which junk?" has a
principled answer in my region: the adjoint one, with the others as its quotients.

**G4. Locality (global → local → infinitesimal → formal → germ).** In this region this is
not a separate direction: it is `W` (T1). "Locally P" = "P after sheafification". One-way
because sheafification has no right adjoint in general.

**G5. Adjoint completion.** The most productive move here: it produced cohesion (G1), `β`
(G3), `Σ ⊣ Ω` (S4), six functors `f^* ⊣ f_*`, `f_! ⊣ f^!`, `⊗ ⊣ Hom`, Kan extensions,
`|−| ⊣ Sing`. One negative result `[my derivation, unverified]`: on lattices of topologies
ordered by inclusion, `induced f` preserves all joins (so `induced ⊣ coinduced`) but sends
the discrete topology on `Y` to the topology of `f`-saturated sets on `X`, which is
discrete only when `f` is injective; so `induced` has no *left* adjoint unless `f` is a
bijection. axes.md §9 "Gap 2" (the missing third adjoint for `induced`/`comap`) is
therefore a contrast cell (axis doesn't act), not a naming gap, at least for topologies.
The same argument should run for σ-algebras; I did not check.

### 2.5 The new move kind, and the glides

**New move kind: Localization (invert a chosen class of maps `W`).** I need this because
the given kinds do not cover it: it is not a reflection (not an involution), not a
translation (adding an axiom to the objects), not a scaling (it does not apply the pattern
to itself), and it is a one-way direction *with structure*: a left adjoint `L` with fully
faithful right adjoint, and a mirror (colocalization / cellularization, right adjoint with
fully faithful left adjoint). `[fact]` each of these is literally a Bousfield or left-exact
localization in the literature: sheafification (`W` = covering sieves), homotopy theory
(`W` = weak equivalences), shape `Π` on `Sh(CartSp)` (`W` = `ℝ → pt`, Dugger), motivic
homotopy (`W` = `𝔸¹ → pt`), `n`-truncation (`W` = `S^{n+1} → pt`), rationalization,
`p`-completion, `K(n)`-localization, étale K-theory (invert the Bott element, Thomason
1985), skeletalization in root B (invert isos). `[speculation]` that these are *one* move
is my claim. If accepted it absorbs T1, T6, T8, G4, and the second generator of root A is
"a localization", of which "a coverage" is one species. Its mirror (colocalization) is
CW-approximation, the Whitehead tower, cellularization. So the pair
localization/colocalization is P1 applied to this move, which is consistent.

**Composite move worth naming: fibre of a one-way direction (obstruction theory).**
`[fact]` Kirby–Siebenmann class ∈ `H⁴(X; ℤ/2)` (fibre of T3 at PL→Top), `k`-invariants
(fibres of T6), descent/Čech `H¹` and Brauer–Manin (fibres of G4), the Warsaw circle
(fibre of `Π` failing to be conservative). `[speculation]` pattern: every one-way direction
produces a cohomology theory measuring its fibre, and that cohomology class has an
*address* (`H^k(X; π_{k−1}(fibre))`). Not a primitive move (it is S4-then-G5 applied to
the unit map) but it is how one-way directions get cells at all.

**Glides** (reflection + half-translation that is a symmetry when neither half is):

- **G1 (glide). Poincaré / Serre / Verdier / Alexander / Koszul / Grothendieck duality** =
  P1 (homology ↔ cohomology) ∘ T5 (shift by `dim`) ∘ P4 (orientation twist) [∘ P2
  (complement) for Alexander]. `[fact]` `H_k ≇ H^k` in general and shift alone is not a
  symmetry; the composite is one on closed oriented manifolds / smooth proper varieties.
  `f^! = f^* ⊗ ω[n]` is the same glide in six-functor clothing. Textbook glide.
- **G2 (glide, speculative). Scale inversion** = G3 (totalize) ∘ G4 (localize at the new
  point). §2.1 P5.
- **P2 on schemes** behaves like a glide (open ↔ closed only after carrying an ideal
  sheaf across), §2.1.

**Quasicrystal remarks** `[speculation]`: dimension has defects at 3, 4; ADE appears
across the region (Platonic solids, Kleinian singularities, McKay, Dynkin, simply-laced
Lie) as a repeated motif with no translation carrying one instance to another, i.e.
long-range order without periodicity. If the project wants a Penrose-tiling analogue,
ADE is the candidate.

### 2.6 Root B's first shell, briefly

Its grid (§1.3) *is* its first shell: T-moves = step the monad (`id → P → F → β → list`),
V-moves = step the quantale (`2 → [0,∞]₊ → [0,∞]_max → Δ`). Reflections: symmetrize
(P3: metric ↔ quasi-metric, fixed locus = symmetric), order-dual on `𝒱`, and P1 (Isbell
for enriched categories, which gives the Isbell completion / tight span of a metric space
`[fact]`). Scaling: S3 (Gromov–Hausdorff). Localization: skeletalize. Translations inside a
cell: the closure-operator axiom lattice `{extensive, monotone, idempotent} + {∪-preserving
(topology), exchange (matroid), anti-exchange (convex geometry / antimatroid), finitary
(algebraic closure)}`, with `[fact]` matroids ↔ antimatroids as the exchange ↔
anti-exchange reflection. mathlib: `Matroid` 22 files, `Antimatroid` 0, `ClosureOperator`
14, `Nucleus` 2, `ApproachSpace` 0.

---

## 3. Sanity check against known math `[speculation]`

### 3.1 Move count

Root A first shell: **6 reflections** (P1–P6), **8 translations** (T1–T8), **5 scalings**
(S1–S5), **5 one-way directions** (G1–G5), **1 new move kind** (localization) that absorbs
T1, T6, T8, G4, plus **2 glides** and **1 named composite** (fibre/obstruction). Net after
absorption: 6 + 4 + 5 + 4 + 1 = **20 distinct first-step moves**. Root B: 2 translation
directions (monad, quantale), 3 reflections, 1 scaling, 1 localization.

Compared with axes.md's "2 reflections + 7 one-way": I find 6 reflections (P2 and the
sign P4 match its two; P1 is its whole witness family promoted to a reflection; P3, P5, P6
are new), and I place 3 of its 7 one-way directions (truncation → T6, locality → `W`,
separation → skeletalization) as instances of localization, leaving forgetting (which
forks), totalization, and adjoint completion as genuinely one-way. Presentation
(stored/derived) I agree is not an axis of mathematics and is not in this shell.

### 3.2 Where known concepts land (spot check)

| concept | cell |
|---|---|
| topological space | seam: root B `(β, 2)`; root A only via convenient subcategories |
| locale | P1 of a topological space; sober = P1-fixed |
| scheme | root A, `T = CRing^op`, `W = Zariski`, values in `Ring` (P1 side carried along) |
| stack, orbifold | S1 of the above / of manifolds |
| manifold | root A `T = ℝⁿ` + local representability |
| Riemannian metric | S5 (tangent) then a section of `S²T*`; needs a line object from root B |
| symplectic / complex / spin structure | S5 then T6-lift `X → BH` over `BG` then `W`-locality (Darboux / Newlander–Nirenberg = "locally flat"); curvature = fibre of that last step |
| Klein geometry vs Cartan geometry | the flat cell vs one localization step *removed* |
| homotopy type | image of `Π` (G1 fork) = `W`-localization at weak equivalences |
| spectrum, generalized cohomology | S4 fixed point; cohomology theories = P1 side of it (Brown) |
| Poincaré duality | glide G1 |
| Bott periodicity | T5 with finite orbit in the S4 column |
| knot | S5 (embedding calculus) on `T = disks, embeddings` |
| condensed set | T2 with `T = profinite`, filled 2019 |
| coarse space | P5 |
| matroid, convex geometry | root B closure-operator lattice, exchange ↔ anti-exchange |
| measure | root A, `V^op`, `W` = countable disjoint covers; thin cell |
| Steen–Seebach counterexamples | root B `(β,2)`, T4 occupancy table |
| GAGA | the theorem that one T3 step is invertible on a subcell |

### 3.3 Empty / thin / co-occupied cells (predictions)

Ordered by how much I'd bet on them being real gaps rather than my ignorance.

1. **Root B grid `?` cells** (§1.3): powerset/filter/list monads × non-boolean quantales.
   The grid exists in print; whichever cells the book leaves unnamed are predictions of the
   crispest kind this region has. **Check the book before trusting my `?`s.**
2. **Locale-side Hausdorff is co-occupied.** `[fact]` there are several inequivalent
   "Hausdorff" axioms for locales (Isbell/strong Hausdorff, Dowker–Strauss family,
   Johnstone's), which collapse to one only under subfitness (Picado–Pultr). A cell in the
   P1-image of T4 with 4+ occupants and no canonical one: undetermined, in the project's
   sense. Same symptom, weaker, for "dimension" (T5) and for "compactness" of locales.
3. **Root A over a metric `T`.** `T` = metric balls with 1-Lipschitz / isometric maps,
   `W` = metric covers. I do not know a named sheaf theory here (Lipschitz manifolds are a
   T3 rung, not this). If it is empty it is the cell where root A would meet root B other
   than at `Top`.
4. **Regularity rungs between `C^∞` and analytic**: Gevrey / Denjoy–Carleman classes exist
   in PDE and o-minimality but not as a manifold category with its own T3 slot. Also
   Hölder `C^α` as a geometry. Thin.
5. **Directed row (P3 off the fixed locus).** Directed homotopy has no settled invariant
   ladder analogous to `π_n`; directed homology is contested. A whole row of the T6 ladder
   is sparse once you leave the groupoidal fixed locus.
6. **Coarse row (P5).** Coarse analogues of separation axioms and of the sheaf condition
   are not established. If P5 is really G3∘G4 then these should be *computable*: apply T4
   and T1 at `∞` in `X⁺`. That is a test of the glide claim.
7. **P6's fourth cell** (covariant into `V^op`): unnamed by me.
8. **Closed-cover locality in topology** (P2 applied to `W`): named in AG (cdh), only
   folk in topology (Mayer–Vietoris for closed covers under side conditions).
9. **Measurable site** (`T` = measurable / standard Borel spaces): thin but filling
   (Jackson 2006, Simpson 2012, Pavlov 2020's Gelfand-type duality for commutative von
   Neumann algebras, which is exactly P1 for this `T`).
10. Small P2 predictions: `border`, "union of an open and a closed set", and per
    `topology.md` the ~160 untwinned open/closed lemma stems.

Cells that were empty and got filled recently, as evidence the grid predicts: condensed
sets (T2, 2019), synthetic algebraic geometry (S2, 2023), measurable Gelfand duality (P1,
2020).

### 3.4 Refuses to land (missing generators)

Ordered by how hard I'd flag it.

1. **The arithmetic direction (Tate twist / weight / Frobenius).** `[fact]` cohomology of
   varieties carries an extra ℤ-grading (Tate twists `ℤ(n)`, Frobenius weights, the Hodge
   filtration) that Betti cohomology does not; `[fact]` Thomason's Bott element
   `β ∈ K₂(R; ℤ/q)` comes from `μ_q = ℤ/q(1)` and inverting it recovers étale K-theory, so
   the topological Bott periodicity generator *is* the Tate twist seen from the topological
   side. `[speculation]` reading: the algebraic column has a free translation (twist) that
   the topological column has folded to period 2. The topological crystal is then a
   projection of a higher-dimensional lattice (motives) along the twist axis, which is
   literally how cut-and-project quasicrystals arise. Frobenius (a natural endomorphism of
   `Id` on the probe category in characteristic `p`) has no topological shadow at all;
   Deninger's programme and Connes–Consani's arithmetic site are attempts to give it one as
   a P3-type flow. **Missing generator: the twist/weight axis.** Nothing in §2 produces it;
   it enters only through the choice `T = CRing^op` and is invisible for every other `T`.
2. **Noncommutative geometry.** `[fact]` Reyes 2012 (Israel J. Math): every contravariant
   functor `Ring → Set` restricting to `Spec` on commutative rings sends `M_n(ℂ)` to `∅` for
   `n ≥ 3`, via Kochen–Specker; same for the Gelfand spectrum on C*-algebras. So the
   P1-mirror cell of "noncommutative algebra" is provably empty at the Set-valued level.
   Connes' "noncommutative space" is that empty cell named by fiat, Mendeleev-style, and
   what fills it is not a probe-side object but a different value category (or none: one
   works on the function side only). **Missing generator: whatever makes P1 an involution
   off the commutative locus**, if anything does. The theorem says it is not a Set-valued
   probe.
3. **Quantity.** Distance, curvature, volume, Hausdorff dimension, Gromov–Hausdorff.
   Root A cannot produce a number; it needs a line object, which is exactly root B's
   quantale. This is the strongest reason I keep two roots. `[fact]` in cohesive settings
   the line object is *derived* (the object `Π` contracts, `ℝ` or `𝔸¹`), so homotopy does
   not need root B; metric geometry does.
4. **Set-theoretic topology.** `[fact]` normal Moore space conjecture, S- and L-spaces,
   Suslin lines, Borel conjecture: occupancy of these cells is independent of ZFC. A
   crystal cannot say whether the cell is empty without an extra generator (the ambient
   axioms), which is outside the region. For the Lean target this is a real decision, not a
   footnote: which cells the formalization *declares* filled depends on which axioms it
   assumes.
5. **`Top` itself**, mildly: it is the seam and belongs cleanly to neither root. Every
   convenient replacement is a root-A cell; every pathological example is a root-B cell.
   A crystal design probably should *not* have "the category of all topological spaces" as
   an object at all, only the two lattices and the seam.

### 3.5 What I would kick first if I were {{user}}

- Whether "localization" deserves to be a primitive move or is a disguised adjoint
  completion. My reason for primitive: the *choice of `W`* carries the geometric content,
  and adjoint completion does not choose anything.
- Whether two roots is honest or whether root B is a degenerate root A (`T` = point,
  probes supplied by a monad). I lean two, on the "no numbers from A, no sheaves from B"
  argument, but it is one argument.
- Whether the cohesion adjoint string already *is* the answer for this region and I have
  merely re-derived it with more cells around it.

## sources leaned on beyond mathlib

- Reyes, *Obstructing extensions of the functor Spec to noncommutative rings*, Israel J.
  Math 2012, arXiv:1101.2239.
- Hofmann, Seal, Tholen (eds.), *Monoidal Topology*, Cambridge 2014 (for the root B grid;
  I did not re-read its tables for this file).
- Picado, Pultr on localic separation; "numerous Dowker–Strauss type Hausdorff axioms
  become one for subfit frames".
- Thomason, *Algebraic K-theory and étale cohomology*, Ann. Sci. ENS 1985.
- Schreiber, *Differential cohomology in a cohesive ∞-topos*; nLab "cohesive topos",
  "Isbell duality", "homotopy hypothesis", "Bousfield localization".
- Barr, *Relational algebras*, 1970; Lawvere, *Metric spaces, generalized logic, and
  closed categories*, 1973.
- Sam, Snowden, *Gröbner methods for representations of combinatorial categories*.
