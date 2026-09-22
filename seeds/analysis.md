# Seed: analysis

Region: real / complex / functional / harmonic analysis, measure + probability, ODE / PDE,
dynamics.

Status legend used throughout:

- **[fact]** — backed by a cited source (mathlib file, named theorem, literature).
- **[spec]** — my construction. Unverified. Kick it.
- **[pred]** — an empty cell: the grid says something should be here and I found no name.
- **[refuses]** — a known concept that no move from the root produces.

Derived from scratch; `mathlib-study/axes.md` was skimmed only to check whether I'd re-found
its axes, not as a starting point.

---

## 0. One-paragraph answer

**[spec]** Analysis has one root, *the limit*, presented as the filter / generalised-point
monad. It is the same root as topology (trivially), as order (limit = directed sup), and as
category theory (limit = Kan extension / adjoint completion). What makes the region *analysis*
rather than topology is not a second root but a **forced self-application**: the root is
applied to the counting numbers to manufacture the value object `[0,∞]` (`ℕ → ℚ≥0 → [0,∞]`
is Cauchy/Dedekind completion plus a top), and then every analytic structure is
"limit-structured space, valued in a limit-completed number system". The algebra on
`[0,∞]` (`+`, `×`, `≤`) is *not* produced by the limit root — it's imported from algebra's
root (the free rig `ℕ`). So the honest seed is `limit ⊗ ℕ`, and analysis is the region
where the limit root eats its own number system.

Two further imports are needed downstream and are flagged as such: a **group** on the domain
(harmonic analysis) and a **copy/delete comonoid** (probability). Neither is a defect of the
root — they mark where analysis fuses with algebra and with category/foundations.

First shell: **5 independent reflections (6 listed), 4 translation families, 4 scalings,
6 one-way directions, and 1 new move kind** (change-of-base / deformation), plus 1 derived
operation (symmetrisation) that isn't a generator but is needed to name known cells.

---

## 1. The root

### 1.1 Candidates considered and why they collapse to one

| candidate | what it explains | why it isn't a separate root |
|---|---|---|
| filter / net / sequence convergence | continuity, derivative, integral, measure (σ-additivity is `μ(⋃Aₙ) = lim μ(A₁∪…∪Aₙ)`) | this *is* the root; the three are presentations (point-free / pointed / ℕ-indexed) |
| Cauchy completion | ℝ from ℚ, Banach from normed, `L^p` from simple functions, Riemann from step functions | a limit that doesn't exist yet gets manufactured: the *adjoint-completion direction* applied to the root, not a second root |
| sup/inf, `liminf`/`limsup` | measures as sups of simple functions, Dedekind reals | order-theoretic presentation of the same root (filter = ideal of a Boolean algebra) |
| ε–δ / scale / "size" | what distinguishes analysis from topology | this is the value object `[0,∞]`, which is the root applied to `ℚ≥0` (§1.3) |
| finite approximates infinite | derivative = difference quotient + limit, integral = finite sum + limit, measure = finite additivity + limit | same root, stressing that every analytic concept is `(finite/algebraic object, limit process)` — the correct *shape* of a cell in this region (§1.4) |

**[fact]** Presentation evidence: mathlib defines `Tendsto f l₁ l₂ := map f l₁ ≤ l₂`
(`Order/Filter/Defs.lean`), makes `Filter` and `Ultrafilter` monads
(`Order/Filter/Map.lean:193`, `Order/Filter/Ultrafilter/Defs.lean:273`), and the one-sided /
punctured / directional limit zoo is five `notation3` lines over `nhdsWithin`
(`continuity-and-limits.md` §4). The directional-variant explosion vanishes under the filter
presentation — that's the root doing its job.

### 1.2 The root, stated so that moves can act on it

**[spec]** Root `R` = the pair

- a **convergence monad** `T` on `Type` (which "generalised points" exist: `Ultrafilter`,
  `Filter`, `ℕ → -`, nets), and
- a **value quantale** `V` (what a "yes/no, and how much" answer looks like: `Prop`/`2`,
  `[0,∞]`, `[0,1]`, distribution functions `Δ`),

together with the relation "`T`-point converges to actual point, to degree `V`".

**[fact, from memory]** This is not my invention: Barr (1970) proved topological spaces are
exactly the lax algebras of the ultrafilter monad over `2`; Lawvere (1973) presented metric
spaces as categories enriched over `([0,∞], ≥, +, 0)`; Clementino–Hofmann–Tholen's
*Monoidal Topology* (2014) fills the `(T, V)` grid: `(Id, 2)` = preorders, `(Id, [0,∞])` =
Lawvere metric spaces, `(β, 2)` = topological spaces, `(β, [0,∞])` = approach spaces,
`(Id, Δ)` = probabilistic metric spaces (Menger 1942). That grid *is* a two-generator periodic
table for the objects of analysis, and it predates this project. I'm adopting it as the
root's shape, not deriving it.

**[fact]** mathlib occupies exactly the four classical cells of it (`(Id,2)`: `Preorder`;
`(β,2)`: `TopologicalSpace`; `(Id,[0,∞])`: `PseudoEMetricSpace`; and `UniformSpace` as a
2-valued shadow of `[0,∞]`). `ApproachSpace`, `QuasiMetric`, `PartialMetric`,
`ConvergenceSpace`: 0 files each (grep over `langlands/.lake/packages/mathlib`).

### 1.3 Why `V = [0,∞]` is the root applied to itself, and why that isn't circular

**[spec]** `[0,∞]` is `ℕ` → localise → complete → adjoin top. Two of those steps are the
limit root (completion, and the ⊤ is a directed sup), one is algebra (localisation to `ℚ≥0`).
So `V` is not a new generator; it's `R` applied to the free rig. Consequence: **analysis is
topology in which the truth values have themselves been completed.** This is why every
analytic theorem has a "soft" (topological, `V = 2`) shadow and a "hard" (quantitative,
`V = [0,∞]`) body — the data↔Prop direction of §5 is literally the change of base `2 ↔ [0,∞]`.

### 1.4 Shape of a cell in this region

**[spec]** Every analytic concept decomposes as `(algebraic/finite skeleton) + (limit along a
filter)`. The skeleton lives in another region; the filter is ours.

| concept | skeleton (imported) | filter (ours) |
|---|---|---|
| derivative | linear map (algebra) | `𝓝[≠] x` |
| integral | finite sum / simple function (algebra) | refinement of partitions / sup over simple functions |
| measure | finitely additive content on a ring of sets (Boolean algebra) | countable monotone union |
| Fourier transform | characters of a group (algebra) | integral (above) |
| Brownian motion | random walk (combinatorics) | scaling limit |
| `L^p` | `ℓ^p` on finitely many points | completion |

**[fact]** mathlib's `IsLittleO l f g`, `IsBigO l f g` take the filter `l` as an explicit
argument (`Analysis/Asymptotics/Defs.lean`), and `HasFDerivAtFilter` likewise — evidence the
"along a filter" parameter is the right slot, and that the root is the same for asymptotics as
for calculus.

---

## 2. First shell: reflections (point group)

Each is an involution on the region. For each: what it swaps, fixed points, what lands, what's
asymmetric in known math.

### R1. Complement on subsets (`s ↦ sᶜ`)

- swaps: open ↔ closed, `Fσ` ↔ `Gδ`, filter ↔ ideal, "large" ↔ "negligible", outer ↔ inner
  (measure, regularity), `liminf` ↔ `limsup` of sets.
- **fixed points:** σ-algebras (closed under complement by axiom). **[fact]** This is *why*
  `measure.md` §1 finds σ-algebra axioms provably self-dual while topology needs `to_dual`
  machinery: topology is **chiral** under R1 (open sets are a handedness), measure theory is
  **achiral**.
- **[spec]** Borel σ-algebra = the R1-symmetrisation of a topology, closed under the ℵ₀
  operations (T3). `BorelSpace` / `OpensMeasurableSpace` glue (1071 hypothesis slots per
  `measure.md`) is the cost of not treating that symmetrisation as a move.
- **the negligible-ideal cell.** **[spec]** R1 applied to "filter of large sets" gives one cell
  with many known inhabitants: finite sets (cofinite filter), null sets (`ae`), meagre sets
  (Baire), `o(1)` functions (`IsLittleO`), compact operators (Calkin quotient, Fredholm =
  "invertible modulo negligible"), infinitesimals (nonstandard), shy / Haar-null sets in
  infinite dimensions. mathlib has `ae`, `IsMeagre`, `IsLittleO`, `IsCompactOperator`,
  `Fredholm` (5 files) — no `Calkin`. The unifying statement "quotient by a σ-ideal of
  negligibles" is exactly the one crystalline pattern `measure.md` §7 singles out
  (`AEMeasurable.mk` discharged into `AEEqFun`).
- **asymmetry in mathlib [fact]:** `OuterMeasure` 32 files, no `InnerMeasure` structure at
  all (only `innerContent` inside `Measure/Content.lean:121`). `InnerRegular` and
  `OuterRegular` both exist as classes.

### R2. Order dual on the value object (`≤ ↔ ≥` on `V`, `0 ↔ ∞`, `sup ↔ inf`)

- swaps: `liminf` ↔ `limsup`, `essInf` ↔ `essSup`, lower ↔ upper semicontinuous, lower ↔
  upper Darboux integral, inner ↔ outer measure (again — R1 and R2 coincide on finite measures
  because `μ(sᶜ) = μ(univ) − μ(s)`), Fatou ↔ reverse Fatou, closure ↔ interior.
- **[fact]** R2 is *not* a quantale automorphism: `([0,∞], +, 0)` has no involution swapping
  `0` and `∞` compatible with `+`. `x ↦ 1/x` swaps them compatibly with `×`, turning `+` into
  parallel-sum. So R2 is a reflection of the order only. On `ℝ`-valued objects it *is*
  realised (by `x ↦ −x`, see R3), which is why sub/super-pairs are symmetric on `ℝ` and
  lopsided on `[0,∞]`.
- **[fact]** mathlib: `Supermartingale` defined (`Probability/Martingale/Basic.lean:59`) but
  appears in 1 file vs `Submartingale` in 8 — the reflection is declared and then not carried.

### R3. Sign on the codomain (`f ↦ −f`)

- swaps: convex ↔ concave, subharmonic ↔ superharmonic, sub- ↔ super-solution (viscosity),
  sub- ↔ super-martingale, subadditive ↔ superadditive, lsc ↔ usc.
- fixed points: harmonic, affine, martingale, additive, continuous.
- **[spec]** R3 is R2 conjugated into `ℝ`. They should be one axis with two realisations
  (order-only on `[0,∞]`, automorphism on `ℝ`); mathlib treats each pair by hand.

### R4. Sign on the domain / time reversal (`t ↦ −t`)

- swaps: `𝓝[<] x` ↔ `𝓝[>] x`, `atBot` ↔ `atTop`, left ↔ right derivative, α-limit ↔ ω-limit
  set, forward ↔ backward orbit, filtration ↔ reverse filtration, martingale ↔ backward
  martingale, càdlàg ↔ càglàd (`Ioc` ↔ `Ico`), retarded ↔ advanced Green's function,
  Itô ↔ backward Itô.
- **fixed points [fact, from memory]:** the *Stratonovich* integral is the time-symmetric
  member of the stochastic-integral family (midpoint rule; Itô is the left-endpoint rule).
  Itô keeps the martingale property and loses the chain rule; Stratonovich the reverse.
  **[spec]** This is a **glide**: neither "Itô" nor "time-reversal" alone is a symmetry of the
  theory, but "reverse time *and* switch endpoint convention" is. mathlib has
  `Probability/BrownianMotion/Basic.lean` (1 file), no stochastic integral of either kind.
- **broken symmetry cell [fact]:** the heat equation is well-posed forward and ill-posed
  backward. So R4 is *not* a symmetry of parabolic PDE — see §6.3 for what that buys.
- **[fact]** `measure.md` §5's "conserved asymmetry" (`∫ a..b` as a signed difference, the
  `if` reappearing as a lemma) is R4 acting on the integral: orientation is R4's charge.

### R5. Op / duality pairing (points ↔ functions on points)

- the general form: `⟨f, μ⟩ = ∫ f dμ`. Every "transform" in analysis is "pair against a
  kernel family". Instances: Riesz–Markov (measures = dual of `C_c`), distributions = dual of
  test functions, `(L^p)^* = L^{p'}`, Fourier (position ↔ frequency), Legendre / Fenchel
  (point ↔ slope), Pontryagin (group ↔ characters), Gelfand (commutative C\*-algebra ↔
  spectrum), Laplace / Mellin / Z-transform.
- **[spec]** Fourier, Laplace, Mellin, Z are *one* reflection (the character transform)
  indexed by a choice of group (`ℝ`, `ℝ≥0` as a semigroup, `ℝ>0` multiplicative, `ℤ`). The
  transform is the op reflection; the group is an imported slot (§7 refuses-2). Radon is
  Fourier composed with restriction, Hilbert is a Fourier multiplier.
- **sub-involution on exponents [fact]:** Hölder conjugacy `p ↦ p/(p−1)` on `[1,∞]`, swapping
  `1 ↔ ∞`, fixing `2`. `L^2` is the self-dual fixed point, which is why Hilbert space is where
  R5 becomes an isomorphism (Riesz representation) and why spectral theory lives there.
  mathlib: `conjExponent` etc., 7 files.
- **R5 twists R6 [fact]:** Fourier exchanges local regularity with decay at infinity
  (Paley–Wiener, uncertainty). So the point group is non-abelian here: R5 conjugates the
  local↔infinity reflection below into the smooth↔decaying reflection.

### R6. Local ↔ at infinity (`𝓝 x` ↔ `cocompact` / `atTop`)

- swaps: uniformity (what's near) ↔ bornology (what's far), continuity at a point ↔ behaviour
  at infinity, compactness ↔ properness / coercivity, `nhds` ↔ `cocompact`, smoothness ↔
  decay (via R5); the one-point compactification adjoins the fixed point of R6.
- **[fact]** mathlib: `Filter.cocompact` (`Topology/Defs/Filter.lean:338`), `Bornology`
  (`Topology/Bornology/Basic.lean:51`), both present; bornology is thin relative to
  uniformity.
- **[spec]** Whether R6 is a genuine reflection or a one-way direction depends on the space:
  on an LCA group with Pontryagin duality it's an honest involution (compact ↔ discrete); in
  general it is only a pairing of two filters. Listed as a reflection because on the classical
  spaces (`ℝⁿ`, LCA groups) it acts involutively.

**Point-group count [spec]:** 6 listed; R2 and R3 are one axis with two realisations, so
**5 independent reflections**. R5 does not commute with R6 (Fourier twist), and R1 ∘ R2 is
the identity on finite measures. So the point group is not `(ℤ/2)^5`; it's a non-abelian
group I have not computed. **[pred]** computing it is a concrete next task and will produce
the glide list.

### Derived operation: symmetrisation

Not a generator. For each reflection `r`, "average with `r`" projects onto the fixed locus:
Stratonovich (R4), principal value / Cesàro (R4 on sums), symmetric derivative (R4), metric
from quasi-metric via `max(d(x,y), d(y,x))` (R4 on the domain order), uniform space from
quasi-uniform, Hermitian part (R5), Borel from topology (R1 + ℵ₀ closure). **[spec]**
Symmetrising usually destroys another structure (Stratonovich loses the martingale property;
symmetrised quasi-metric loses the order it encoded). That loss is the glide signature.

---

## 3. First shell: translations

One-step axiom additions that land on the same kind of pattern.

### T1. The lax-algebra axioms (generated by scaling S1)

**[fact, from memory]** For `(T, V)`-structures the two axioms are reflexivity ("a point
converges to itself" / `d(x,x) = 0`) and transitivity ("limits of limits are limits" /
triangle inequality). Both = topological space / Lawvere metric.

| refl | trans | `V = 2` | `V = [0,∞]` |
|---|---|---|---|
| ✓ | ✓ | topological space | Lawvere (pseudo-quasi-extended) metric |
| ✓ | ✗ | pseudotopological / convergence space | semimetric (no triangle) |
| ✗ | ✓ | **[pred]** unnamed | partial metric (Matthews 1994, domain theory: `d(x,x) ≠ 0` measures "how undefined `x` is") |
| ✗ | ✗ | convergence relation | distance function |

**[pred] "partial topology"**: the `V = 2` twin of partial metrics — a convergence structure
where a principal ultrafilter need not converge to its own point. Domain theory is the likely
home (partial elements). I found no name for it. Most interesting empty cell in the shell:
the metric side is filled and cited, the topological side is blank, and the grid says the
translation is uniform in `V`.

### T2. The metric cube (`V = [0,∞]` only)

Five independent axioms: reflexive, triangle, **symmetric**, **separated**, **finite**. `2^5 =
32` cells. Named cells I can cite: metric (all five), pseudometric (¬sep), extended metric
(¬fin), quasi-metric (¬sym), semimetric (¬tri), Lawvere metric (¬sym ¬sep ¬fin), partial
metric (¬refl, with a modified triangle). Ultrametric is a *stronger* triangle — a change of
tensor on the quantale (T4 / N1), not a cube cell.

**[fact]** mathlib fills 4 of 32: `PseudoMetricSpace`, `MetricSpace`, `PseudoEMetricSpace`,
`EMetricSpace` — the `{sep} × {fin}` square. `sym` is never dropped (0 files for
`QuasiMetric`) even though quasi-metrics are where Finsler geometry, Minkowski gauges,
asymmetric transport costs, and — under S3 — KL divergence live. **[spec]** The `sep` bit is
the *separation* one-way direction of `axes.md` §5.6 appearing as a translation; they are the
same thing seen from the two sides of the quotient.

### T3. The cardinal parameter `κ ∈ {finite, ℵ₀, arbitrary}`

The most consequential translation in the region. **[spec]** Set-systems closed under
`(∪ of arity a, ∩ of arity b, complement?)`:

| `a` (∪) | `b` (∩) | no complement | with complement |
|---|---|---|---|
| fin | fin | distributive lattice of sets | Boolean algebra |
| ℵ₀ | fin | σ-frame (pointfree measure theory) — **absent mathlib** | collapses → σ-algebra |
| arb | fin | topology / frame | collapses → complete BA |
| ℵ₀ | ℵ₀ | σ-complete lattice of sets; monotone class is the directed weakening | **σ-algebra** |
| arb | arb | Alexandrov topology | complete Boolean algebra |
| fin | ℵ₀ / arb | R1-mirrors of the rows above (closed-set presentations) | collapse |

**[spec]** Under complement (R1) the two arity slots are swapped, so every cell *with*
complement must sit on the diagonal `a = b` — that is the structural reason σ-algebras are
symmetric and topologies aren't, and the reason `measure.md` §1 finds `TopologicalSpace` /
`MeasurableSpace` "identical designs with no shared abstraction": they are the `(arb, fin, ¬)`
and `(ℵ₀, ℵ₀, ✓)` cells of one table. **[pred]** the shared abstraction is the table row
itself, parametrised by `(a, b, complement-bit)`.

**[spec] Analysis is the `κ = ℵ₀` column.** Finite column = combinatorics / Boolean algebra
/ charges (`AddContent`, 8 files); arbitrary column = topology / order / τ-additive measures /
valuations on locales (absent mathlib). The `ℵ₀` column is where sequences suffice
(`FrechetUrysohnSpace`, first countability, separability, `SecondCountableTopology`, Baire =
countable intersection of dense opens, σ-additivity, σ-finiteness). `continuity-and-limits.md`
§5 records every countability hypothesis as "the toll" for choosing sequences over nets — in
this table that toll is the price of sitting in the middle column while using the
arbitrary-column language (filters). **[pred]** the arbitrary column of *measure* theory
(locale-valued measures, no non-measurable sets: Simpson, Vickers) is a known but unformalised
cell; the finite column of *topology* (finite spaces = preorders) is filled.

### T4. Strengthening the triangle: Archimedean → ultrametric

Listed under translations because it's "add an axiom" (`d(x,z) ≤ max(d(x,y), d(y,z))`), but
it's really a change of tensor on `V` (N1). **[fact]** mathlib: `IsUltrametricDist`,
`Nonarch*`, 63 files; `tower-and-numbers.md` §A.5 finds the non-archimedean side only
additive (`NonarchAddGroupSeminorm`, no multiplicative twin). Consistent with `[0,1]_× ≅
[0,∞]_+` being a presentation (`−log`) rather than a reflection: `Valuation` (×) and
`AddValuation` (+) are the same cell twice.

---

## 4. First shell: scalings (pattern applied to itself)

### S1. `T` applied to `T`: filters of filters

**[fact]** The monad multiplication `Filter (Filter X) → Filter X` (mathlib `Filter.monad`,
`Order/Filter/Map.lean:193`). Iterated limits, Moore–Osgood, and — via Barr — the *axioms*
of T1: reflexivity is the unit law, transitivity is the multiplication law. **[spec]** So T1
is not independent: it is S1's coherence conditions.

### S2. `R` applied to `Hom(X, Y)`: convergence of convergences

Pointwise / uniform / compact-open / `L^p` / in-measure / in-distribution convergence;
equicontinuity and Arzelà–Ascoli (compactness one level up); weak and weak-\* topologies (=
S2 ∘ R5); Banach–Alaoglu (compactness at the S2 ∘ R5 level). **[fact]** mathlib:
`UniformFun` 12 files, `Equicontinuous`, `ArzelaAscoli` 4 files.

### S3. Measure applied to measure: the Giry monad

**[fact]** `MeasureTheory/Measure/GiryMonad.lean`; kernels = Kleisli arrows
(`Probability/Kernel/`, ~20 files); `CategoryTheory/MarkovCategory/`,
`Probability/Kernel/Category/Stoch.lean`. **[spec]** Probability theory is S3 plus one
imported generator (copy/delete, §7 refuses-1): random measures, disintegration, conditional
distributions, de Finetti (exchangeable = mixture of iid — a fixed-point-of-S3 theorem),
Kolmogorov extension (S3 along a projective system). KL divergence lands here as a T2 cell
(reflexive, separated, ¬symmetric, ¬triangle) on the S3-object; Legendre/Fenchel (R5) pairs
entropy with log-partition.

### S4. Iteration and self-similarity: fixed points of scaling

**[spec]** Applying a *morphism* to itself (`f ∘ f`, orbits) is scaling on arrows; ω-limit
sets are `atTop` pushed along an orbit (`omegaLimit`, 1 file), invariant measures are fixed
points of pushforward (S3 ∘ S4), ergodic theorems say the S4 fixed point equals the integral.
The **fixed points of the scaling move** form a cell type of their own: Gaussian (CLT: the
fixed point of convolve-and-rescale), stable laws (all such fixed points), Brownian motion
(scaling limit of random walk, Hölder-`1/2` self-similarity — the Itô correction `dW² = dt` is
the scaling exponent showing up in the chain rule), heat kernel (self-similar solution),
Feigenbaum constants, fractals / Hausdorff measure (`hausdorffMeasure`, 5 files), wavelet
multiresolution. Higher derivatives / jets / Taylor and iterated integrals / Fubini are the
tame instances (`ContDiff n`: the `n` is a translation parameter *generated* by scaling).

**[spec] two scaling behaviours.** Closure-of-closure = closure, completion-of-completion =
completion: idempotent. Filter-of-filter, measure-of-measure: not idempotent (`ββX ≠ βX`).
The idempotent ones are the Prop-flavoured presentations of the root, the non-idempotent ones
the data-flavoured. If right, "is the scaling idempotent" is a fingerprint of which side of
the data↔Prop direction a concept sits on.

---

## 5. First shell: one-way directions

### D1. Data ↔ Prop, and the third column

**[fact]** `continuity-and-limits.md` §3: `HasDerivAt` (Prop) vs `deriv` (data, junk `0`);
`Tendsto` vs `Filter.lim` (choice); `HasSum` vs `tsum`. **[spec]** The direction has **three**
columns, not two: Prop / data-with-junk / **data-with-modulus** (constructive: Cauchy sequence
plus rate; Bishop). The modulus column is *quantitative analysis*: Lipschitz, Hölder, `IsBigO`
rates, moduli of continuity, uniform integrability (= modulus of integrability), mixing rates.
Tao's soft/hard analysis split is D1 restricted to this region. **[fact]** mathlib:
`LipschitzWith` 86 files, `HolderWith` 3, "modulus of continuity" appears only in a comment
(`Analysis/Calculus/MeanValue.lean:812`), no structure.

**[pred] modulus of measurability.** Every Prop in the region should have a modulus twin.
`Continuous` → modulus of continuity; `Tendsto` → rate; `Integrable` → uniform integrability;
`Measurable` → ? Lusin's theorem supplies it: "continuous off a set of measure `ε`", with `ε`
as the modulus. I found no structure anywhere packaging that. Second most interesting empty
cell.

### D2. Forgetting (the structure filtration)

`normed → metric → uniform → topological → convergence`, and the R6-mirror
`metric → bornological`. `measure → σ-ideal of null sets → ae filter`. `norm → seminorm`
(this is T2's `sep` bit). **[spec]** Each forgetful step has left and right adjoints that are
the region's completions and coreflections (D3).

### D3. Adjoint completion — both handednesses

Left adjoints (free / complete): Cauchy completion (`UniformSpace.Completion`, 41 files),
Stone–Čech (12), Carathéodory extension (25), Kolmogorov / projective-limit measures (1),
Hahn–Banach (13), Bohr compactification (4), one-point compactification (`OnePoint`, 22),
Daniell integral (0), sobrification. Right adjoints (coreflections / "generated"): sequential
coreflection, k-ification / compactly generated, `Measure.trim`
(`MeasureTheory/Measure/Trim.lean:36`, restriction along a σ-algebra inclusion — `measure.md`
notes it has no notation while `restrict` does), bornological / barrelled coreflections of
locally convex spaces. **[fact]** the left column is roughly 10× heavier in mathlib than the
right. **[spec]** That's the same lopsidedness `axes.md` §6.7 flags (looking for *the* dual,
never the third term of `Lan ⊣ res ⊣ Ran`).

### D4. Totalisation / junk

`deriv = 0`, `∫ = 0` (twice: not integrable, and codomain incomplete), `tsum = 0`,
`Filter.lim` = arbitrary, `ℝ≥0∞` truncated subtraction and `0·∞ = 0`, `eLpNorm f 0 = 0`
(all from `measure.md` §7). **[fact]** `∫⁻` has no junk because its codomain is a complete
lattice — junk is needed exactly when the value object isn't complete under the relevant
limit, i.e. when §1.3's self-application hasn't been carried far enough. **[spec]** junk is
harmless iff a quotient eats it (measure.md's crystalline example). Where the quotient should
be: a.e.-equality for integrals (`L^p` does this), **germs for derivatives** — define the
derivative on `Filter.Germ (𝓝[s] x)`, and `UniqueDiffWithinAt` becomes the statement "this
germ determines the derivative", which is what it is. `fderivWithin`'s junk
(`continuity-and-limits.md` §3) is the cost of differentiating a function instead of its germ.
mathlib has `Filter.Germ`; the derivative is not defined on it.

### D5. Locality (global ↔ along a filter ↔ germ ↔ jet ↔ formal series)

`Continuous` / `ContinuousAt` / `ContinuousWithinAt` / `ContinuousOn`; global vs local
solutions (blow-up); function → germ → jet → Taylor series. **[fact]** The direction
*collapses* for analytic / holomorphic / harmonic functions (identity theorem: germ determines
function) and does not for smooth / continuous / measurable (bump functions). That is the
**rigid ↔ flexible** dichotomy. **[spec]** It is not a move; it's a *property* of a cell:
"does D5 have a section here". Cells where it collapses: holomorphic, real-analytic, harmonic,
elliptic-PDE solutions, polynomial. Cells where it doesn't: `C^k`, `C^∞`, `L^p`, measurable. A
crystal-shaped library should carry the bit explicitly.

### D6. Separation (pseudo ↔ separated)

Folded into T2's `sep` bit; the quotient side is D4's "quotient that eats junk". One
direction, two faces.

---

## 6. New move kind needed: change of base / deformation (N1)

### 6.1 Why the existing kinds don't cover it

Replacing `V = 2` by `V = [0,∞]` (topology → approach space; `Continuous` → `LipschitzWith`),
or `+` by `max` on `[0,∞]` (archimedean → ultrametric), or `ℝ` by `ℂ` as the base field, or
`ℝ` by `ℚ_p`:

- not a reflection: not involutive (`2 ⊂ [0,∞]` is a sub-quantale, not a mirror);
- not a translation: the result is not the same pattern shifted by one axiom (`[0,∞] → 2`
  discards *all* quantitative content);
- not a scaling: nothing is applied to itself.

It is a **substitution in a generator slot**, and — the important part — it typically comes as
a **one-parameter family with a special fibre**: Maslov dequantization (`(ℝ, +, ×)` → tropical
`(ℝ, max, +)` as `ħ → 0`), semiclassical limit, `q → 1`, vanishing viscosity (viscosity
solutions of Hamilton–Jacobi), entropic regularisation `ε → 0` (Schrödinger bridge →
optimal transport), Wick rotation `t ↦ it` (heat ↔ Schrödinger), Berkovich hybrid spaces
(complex ↔ non-archimedean over `Spec ℤ`), scaling limits (discrete ↔ continuum). The
endpoints are cells; the family is a *path* in the crystal, and the special fibre is where a
symmetry appears or breaks.

**[spec]** Name: **deformation**. Relation to the given kinds: a scaling fixed point (S4) is
the endpoint of a deformation, so S4-fixed-points and N1-special-fibres are the same cells
seen from two directions. Whether N1 should be a *generator* or is secretly "translation along
a continuous parameter" is the main thing I'd want kicked. My reason for keeping it separate:
translations land on the same pattern, deformations land on a *different* pattern and the
interesting content is the jump at the special fibre.

### 6.2 Cells N1 opens

| slot | classical value | other fibres | mathlib |
|---|---|---|---|
| `V` | `[0,∞]_+` | `2` (topology), `[0,∞]_max` (ultrametric), `[0,1]_×` (≅ classical, `−log`), `Δ` (probabilistic metric), `[0,1]` fuzzy | `2`, `[0,∞]_+`, `_max` yes; `Δ` no |
| `T` | ultrafilter / filter | identity (order / metric), `ℕ → -` (sequences), list / free-monoid (multi-ordered; "metric multicategories" **[pred]**) | `Filter`, `Ultrafilter`, sequences |
| base field | `ℝ` | `ℂ` (rigidity: D5 collapses), `ℚ_p` (ultrametric: T4), `ℝ` with `ħ` (quantum) | `ℝ`, `ℂ`, `Padic` 29 files |
| `κ` | `ℵ₀` | finite, arbitrary (T3) | `ℵ₀` almost everywhere |
| commutativity | commutative | noncommutative (C\*-algebra as "noncommutative topology", von Neumann as "noncommutative measure theory", free probability) | C\*-algebras partly; free probability 0 |

**[spec]** The last row: noncommutative analysis is N1 applied *after* R5 — Gelfand duality
says commutative C\*-algebras *are* compact Hausdorff spaces, so deforming commutativity on
the algebra side produces "spaces" with no points. That is the pointfree column of T3 reached
by a different road, and the two should agree somewhere (Connes / Vickers).

### 6.3 PDE classification as a symmetry-breaking table

**[spec]** Elliptic / parabolic / hyperbolic are indexed by which of the shell's symmetries
they respect:

| type | R4 (time reversal) | D5 (locality) | representative |
|---|---|---|---|
| elliptic | no time | collapses (rigid, analytic hypoellipticity, max principle) | Laplace |
| hyperbolic | symmetric | preserved exactly (finite propagation speed) | wave |
| parabolic | **broken** (well-posed one way) | collapses forward (instant smoothing), infinite speed | heat |
| Schrödinger | symmetric via conjugation | dispersive, neither | = Wick-rotated parabolic (N1) |

The signature of the symbol (definite / indefinite / degenerate quadratic form) is an algebra
import (Sylvester). The *analytic behaviour* is the crystal reading. mathlib has 0 files on
the heat equation as such, `Sobolev` 3.

---

## 7. Sanity check: what lands, what's empty, what refuses

### 7.1 Landings worth recording

- **Asymptotics = calculus.** `IsLittleO l`, `HasFDerivAtFilter` — same filter slot; Landau
  notation is R1 (negligible ideal) applied to `atTop`; the derivative is `IsLittleO (𝓝 x)`.
  **[fact]** that's literally mathlib's definition of `HasFDerivAtFilter`.
- **Baire vs measure.** Two negligible σ-ideals on `ℝ` (meagre, null), neither refining the
  other. See refuses-3.
- **Spectral theorem** = R5 turning an operator into a multiplication operator, at the
  self-dual exponent `p = 2`.
- **Fredholm / Calkin** = D4-quotient by the negligible ideal of compact operators; index =
  algebra import (dimension).
- **Ergodic theory** = S4 ∘ S3; **chaos** = failure of S1's interchange (limit doesn't commute
  with iteration) [spec].
- **Distributions** = R5 ∘ D3 (dual of the completion of test functions); Sobolev = D1
  modulus column applied to derivatives.
- **Optimal transport** = T2 quasi-metric on the S3 object, plus R5 (Kantorovich duality).

### 7.2 Empty cells (predictions), ranked by how confident I am the cell is real

1. **[pred] partial topology** — T1's `(¬refl, trans, V = 2)`. Metric twin named (partial
   metrics); topological twin blank.
2. **[pred] modulus of measurability** — D1's third column at `Measurable`; Lusin's theorem
   is the existence proof of the cell's content, no structure carries it.
3. **[pred] the `(a, b, ¬)` set-system row** as one abstraction generalising `TopologicalSpace`
   and `MeasurableSpace` — T3; the σ-frame cell `(ℵ₀, fin, no ¬)` is named in the pointfree
   literature and empty in mathlib, and is the natural home of the Borel/`borelize` glue.
4. **[pred] `InnerMeasure`** as the R1/R2 mirror of `OuterMeasure`, with Carathéodory's
   inner construction; mathlib has only `innerContent` on a Haar content.
5. **[pred] quasi-metric layer** (T2 `¬sym`): 0 in mathlib; Finsler, gauges, KL, asymmetric
   transport costs all sit there.
6. **[pred] the coreflection column** (D3 right adjoints): `Measure.trim` without notation,
   sequential coreflection, k-ification — the systematic right-adjoint twin of every completion.
7. **[pred] `(List, [0,∞])` and `(β, Δ)`** cells of the monoidal-topology grid: the latter
   ("probabilistic approach spaces") exists in the literature (Jäger), the former I can't
   find named.
8. **[pred] arbitrary-`κ` measure theory** (locale-valued / τ-additive): named (Simpson,
   Vickers), unformalised.
9. **[pred] the time-symmetric member of each R4-broken family**: Stratonovich for SDE;
   Schrödinger as the Wick-rotated heat equation — whether every R4-chiral cell has such a
   twin is the prediction.

### 7.3 Refuses to land (missing generators), ranked by how hard I'd flag them

1. **[refuses] Independence / product / copy-delete.** Independence is "the joint law
   factors through the product" — a *monoidal* statement. No move from the limit root
   produces a tensor product or a comonoid. **[fact]** mathlib itself now locates it outside
   analysis: `CategoryTheory/MarkovCategory/Basic.lean`, with `Stoch` under
   `Probability/Kernel/Category/`. Probability = S3 (Giry) + this imported comonoid. Hardest
   flag: without it half the region (independence, Fubini as a *structure*, conditional
   expectation as the comonoid's right adjoint, Bayes) has no address.
2. **[refuses] Group on the domain** (convolution, Haar, characters, Fourier as a *specific*
   R5). R5 says "pair against a kernel"; *which* kernel family is canonical needs a group.
   Harmonic analysis = analysis ⊗ group. `IsHaarMeasure` 9 files, `PontryaginDual` 1.
3. **[refuses, and the strangest] Erdős–Sierpiński duality.** **[fact, from memory]** Under
   CH there is an involution of `ℝ` swapping meagre sets and null sets (Sierpiński 1934,
   Erdős 1943). So the two inhabitants of R1's negligible-ideal cell are related by a
   reflection *whose existence is independent of ZFC*. The point group's size is not
   determined by the axioms of mathematics. Nothing in the crystal picture as given
   anticipates a symmetry present in some models and absent in others; the periodic-table
   analogy has no slot for it. I'd flag this as evidence that **foundations is a generator
   slot of the crystal, not a floor under it.**
4. **[refuses] Rigidity of `ℂ`.** Complex analysis lands (N1 base-field row, D5 collapsed),
   but *why* changing `ℝ → ℂ` annihilates D5 is not produced by any move — it's a theorem
   that one generator substitution kills a direction. The crystal needs a way to say "this
   move is degenerate in this cell" (inert-gas analogue).
5. **[refuses] Degree / index / Brouwer.** Banach's fixed point is D3 (completion); Brouwer,
   Schauder, Leray–Schauder degree, Atiyah–Singer are algebraic-topology imports. The index
   is where analysis meets a region with a different root and I cannot produce it from
   `limit ⊗ ℕ`.
6. **[refuses, mild] Choice / non-measurable sets.** Vitali, Banach–Tarski: why
   `Measurable` must gate anything at all is a foundations import (same slot as 3). The
   pointfree `κ`-column (7.2 #8) is the cell where this refusal is known to disappear.

---

## 8. Cross-region claims

**[spec]** stated for other seeds to check against:

- Same root as topology, order, category: yes, with the specific claim that analysis is the
  region where the root is applied to its own truth values (§1.3). If order's seed says
  "directed sup / completion" and category's says "Kan extension / adjoint completion", those
  are this root under D3; if algebra's seed contains "completion" (profinite, `p`-adic,
  formal power series) that is this root applied inside algebra, not a separate one.
- Analysis is the `ℵ₀` column of a `κ`-graded family whose finite column is
  combinatorics/algebra and whose arbitrary column is topology/order (T3). If the other seeds
  find `κ` too, the columns should line up.
- The `to_additive` "fake axis" from `axes.md` reappears here as `[0,1]_× ≅ [0,∞]_+` via
  `−log` (`Valuation` vs `AddValuation`). Same verdict: presentation, not reflection.
- Two imports are required and locate the region's boundary: copy/delete comonoid (from
  category/foundations) and group (from algebra). A third — foundations as a *generator* (CH
  toggling a reflection) — is the one I'd most like another region to confirm or kill.

## 9. What I did not do

- Did not compute the point group (§2, count line). The commutation relations R5/R6 and
  R1/R2 are stated; the rest are unchecked.
- Did not go past the first shell: no second-shell cells (e.g. the derivative's own shell,
  where Hölder conjugacy and the `n` in `ContDiff n` live).
- Literature claims (Barr, Lawvere, Clementino–Hofmann–Tholen, Matthews, Menger, Jäger,
  Erdős–Sierpiński, Simpson/Vickers) are from memory, marked "fact, from memory", and not
  checked against sources. Each is a named theorem or book and should be cheap to verify.
- mathlib file counts are `grep -rIl` over `langlands/.lake/packages/mathlib/Mathlib` on
  2026-09-22 and are coarse (substring matches).
