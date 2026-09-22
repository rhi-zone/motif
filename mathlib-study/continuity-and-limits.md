# Continuity variants and limits: where the ad-hoc structure comes from

Source read: `langlands/.lake/packages/mathlib`, rev `520045ab14e26149ee970e2e617ca04b09bde5d6`.
All counts below are **ballpark**: they come from grepping declaration *names* out of
`^theorem|lemma <name>` across `Mathlib/**.lean` (~185k declarations), then substring-matching.
They over- and under-count (name conventions are not perfectly regular, `iff` lemmas mentioning
two notions get counted twice, `simp`-generated names are not counted). Treat every number as
"order of magnitude", never as exact.

---

## 1. The four continuity predicates

### What is actually defined

`Mathlib/Topology/Defs/Basic.lean:154`

```
structure Continuous (f : X → Y) : Prop where
  isOpen_preimage : ∀ s, IsOpen s → IsOpen (f ⁻¹' s)
```

`Mathlib/Topology/Defs/Filter.lean:179,185,191`

```
def ContinuousAt       f x   := Tendsto f (𝓝 x)    (𝓝 (f x))
def ContinuousWithinAt f s x := Tendsto f (𝓝[s] x) (𝓝 (f x))
def ContinuousOn       f s   := ∀ x ∈ s, ContinuousWithinAt f s x
```

**The first and most important asymmetry: `Continuous` is not in the same family as the other
three.** It is a one-field `structure` over open preimages, not a `Tendsto` instance. The
docstring says why, in so many words: *"Registered as a structure to make sure it is not unfolded
by Lean."* So the choice of primitive here is an *elaborator-performance* choice, not a
mathematical one. Three of the four notions live in the filter language; the fourth lives in the
open-set language, and a lemma (`Topology/Continuous.lean:152`,
`continuous_iff_continuousAt`) glues them with a real two-sided proof, not `Iff.rfl`.

### Are the specialisations defeq?

Mixed, and the mix is itself the finding.

- `ContinuousWithinAt f s x → Tendsto f (𝓝[s] x) (𝓝 (f x))` is proved by `h`
  (`Topology/ContinuousOn.lean:39`, `ContinuousWithinAt.tendsto`). Defeq, as expected — it is a
  plain `def`, not a structure. The docstring there is candid about why the wrapper exists at all:
  *"We register this fact for use with the dot notation, especially to use `Filter.Tendsto.comp`
  as `ContinuousWithinAt.comp` will have a different meaning."* So: **the named predicate exists
  to own a namespace.** That is a real, concrete answer to "why do the four exist if everything is
  `Tendsto`" — dot-notation namespacing, not mathematics.
- `continuousWithinAt_univ` (`Topology/ContinuousOn.lean:43`) is an `↔` proved by
  `rw [ContinuousAt, ContinuousWithinAt, nhdsWithin_univ]`. It is *not* `Iff.rfl`, because
  `nhdsWithin_univ : 𝓝[univ] a = 𝓝 a` (`Topology/NhdsWithin.lean:77`) is itself proved, not
  definitional — `𝓝 x ⊓ 𝓟 univ` does not reduce to `𝓝 x`. So the `s = univ` collapse is
  propositional, not definitional, even inside the filter family.
- `continuousOn_univ` (`Topology/ContinuousOn.lean:48`) crosses into the structure world and needs
  a full `simp` call.

So the "one general notion, three special cases" story is true mathematically and false
operationally. Nothing collapses by `rfl`.

### How much duplication

Declaration names mentioning each (ballpark, case-insensitive substring):

| notion | ~names |
|---|---|
| `continuousWithinAt` | 400 |
| `continuousOn` | 741 |
| `continuousAt` | 519 |
| anything "continuous" | 4481 |

Subtracting, roughly **2800 names are about plain `Continuous`** and ~1660 about the three
relativised forms.

Literal four-fold repeats: I normalised each name by replacing its variant token with `@` and
counted stems that appear in all four spellings. Result: **75 dotted stems** (e.g.
`@.comp`, `@.smul`, `@.pow`, `@.star`, `@.fst`, `@.mul_const`, `@.cexp`, `@.finset_inf`) and
**94 lowercase stems** (e.g. `@_id`, `@_iff`, `@_snd`, `@_aeval`, plus whole sub-families like
`LowerSemi@.add'`, `Equi@.comp`, `UpperHemi@.inter` — note the semicontinuity and
equicontinuity hierarchies replicate the same 4-way split *again*). Another ~165 stems appear in
2 or 3 of the 4. So call it **~170 statements written out four times, ~165 more written out two
or three times** — a few hundred lemmas that a uniform design would state once.

That is a lower bound on the waste, not an upper one: it only catches stems that survived naming
consistency.

### Missing duals

- `nhdsSet` and `nhdsSetWithin` (`𝓝ˢ`, `𝓝ˢ[t] s`) exist in `Topology/Defs/Filter.lean`, but there
  is no `ContinuousAtSet`/`ContinuousWithinSet` family to match. The point-based half of the
  square is built out, the set-based half is not.
- `SeqContinuous` (`Topology/Defs/Sequences.lean:66`) has **no** `At`/`WithinAt`/`On` variants at
  all — ~3 declarations carry the name. See §4.

---

## 2. The differentiability grid: the same explosion, times three

Yes, the pattern repeats, and worse — there are **three** multiplying axes.

**Axis A (locality):** `…AtFilter` / `…WithinAt` / `…At` / `…On` / global.
**Axis B (codomain dimension):** `fderiv`-world (general, `E →L[𝕜] F`) vs `deriv`-world
(1-dimensional, value in `F`).
**Axis C (ambient):** vector space vs manifold (`mfderiv`, `MDifferentiable`, `HasMFDerivAt`).

Take one operation, addition. These all exist as separate declarations:

```
HasFDerivAtFilter.add   HasFDerivWithinAt.add   HasFDerivAt.add   HasStrictFDerivAt.add
HasDerivAtFilter.add    HasDerivWithinAt.add    HasDerivAt.add    HasStrictDerivAt.add
DifferentiableWithinAt.add  DifferentiableAt.add  DifferentiableOn.add  Differentiable.add
HasMFDerivWithinAt.add  HasMFDerivAt.add
MDifferentiableWithinAt.add MDifferentiableAt.add MDifferentiableOn.add MDifferentiable.add
```

**18 declarations for "the derivative of a sum".** `.comp` gives the same 18. Plus the
`deriv_add` / `derivWithin_add` / `fderiv_add` / `fderivWithin_add` *computation* lemmas on top,
which are a different shape (equation rather than predicate) and so genuinely can't be merged with
the above — but still multiply across the same axes.

Ballpark name counts, made exclusive (a name is attributed to its longest matching token):

| notion | ~names |
|---|---|
| `HasFDerivAtFilter` | 53 |
| `HasFDerivWithinAt` | 216 |
| `HasFDerivAt` | 252 |
| `HasStrictFDerivAt` | 178 |
| `HasDerivAtFilter` | 52 |
| `HasDerivWithinAt` | 217 |
| `HasDerivAt` | 325 |
| `HasStrictDerivAt` | 144 |
| `DifferentiableWithinAt` | 353 |
| `DifferentiableAt` | 402 |
| `DifferentiableOn` | 299 |
| `Differentiable` (plain) | 312 |
| `fderivWithin` | 640 |
| `fderiv` (not `fderivWithin`) | 1033 |
| `derivWithin` (not `fderivWithin`) | 512 |
| `mfderivWithin` | 110 |
| `mfderiv` | 213 |
| `MDifferentiable`* | 405 |

\* includes its own `At`/`WithinAt`/`On` sub-variants.

Stems appearing in **all four** of `HasFDerivAt` / `HasFDerivWithinAt` / `HasDerivAt` /
`HasDerivWithinAt`: **68**. That is the `deriv`-vs-`fderiv` axis multiplying the locality axis,
measured directly.

The file docstring of `Mathlib/Analysis/Calculus/Deriv/Basic.lean` admits this outright under
*Implementation notes*: *"Most of the theorems are direct restatements of the corresponding
theorems for Fréchet derivatives."*

### Where the primitive sits — and it sits differently than in topology

Calculus actually *does* have the unifying primitive that topology lacks
(`Analysis/Calculus/FDeriv/Defs.lean:107`):

```
structure HasFDerivAtFilter (f) (f') (L : Filter (E × E)) where
  isLittleOTVS : (fun p ↦ f p.1 - f p.2 - f' (p.1 - p.2)) =o[𝕜; L] (fun p ↦ p.1 - p.2)
```

and then

```
HasFDerivWithinAt f f' s x := HasFDerivAtFilter f f' (𝓝[s] x ×ˢ pure x)
HasFDerivAt       f f'   x := HasFDerivAtFilter f f' (𝓝 x    ×ˢ pure x)
HasStrictFDerivAt f f'   x := HasFDerivAtFilter f f' (𝓝 (x, x))
```

The filter lives on `E × E` precisely so that strict differentiability (both arguments moving) is
the *same* primitive at a different filter. That is the crystalline move, and it is a genuinely
good one. But notice the tell: `HasFDerivAt` is **not** `HasFDerivWithinAt … univ`; it is a
sibling instantiation. `hasFDerivWithinAt_univ` (`FDeriv/Basic.lean:225`) is again a `simp`-proved
`↔`, not `rfl`.

Meanwhile the *definitions* `fderiv` / `deriv` go the other way:

```
fderiv 𝕜 f x      := fderivWithin 𝕜 f univ x        -- FDeriv/Defs.lean:158
derivWithin f s x := fderivWithin 𝕜 f s x 1         -- Deriv/Basic.lean:145
deriv f x         := fderiv 𝕜 f x 1                 -- Deriv/Basic.lean:153
```

So on the *data* side the general notion is primitive and the specialisation is derived, while on
the *predicate* side they are siblings. Two different relationships between "general" and
"special" inside one theory, for no stated reason. **Speculation:** the data side could afford
`univ` as a definitional unfolding because `fderivWithin` is `irreducible_def` anyway (nothing
unfolds through it, so there is no elaboration cost to pay), whereas the predicates are unfolded
constantly by `fun_prop`/`simp`. I did not find a docstring confirming this — label it a guess.

### A stale docstring, which is itself evidence

`Analysis/Calculus/FDeriv/Defs.lean` header says:

> `HasFDerivAt f f' x := HasFDerivWithinAt f f' x univ`

This is **wrong on two counts** against the actual code 100 lines below: it is not defined that
way (it is a separate `HasFDerivAtFilter` instantiation), and the argument order is wrong
(`HasFDerivWithinAt f f' s x`, not `… x univ`). The "general notion with special cases" story is
what the authors *believe* the design is; the code stopped matching it and nobody noticed, because
nothing depends on the collapse being definitional.

### `HasStrict*` exists to dodge duplication, and creates duplication

Same header, verbatim:

> `HasStrictFDerivAt` … *"is defined here only to avoid proving theorems like
> `IsBoundedBilinearMap.hasFDerivAt` twice: first for `HasFDerivAt`, then for
> `HasStrictFDerivAt`."*

That sentence is slightly garbled but the intent is clear, and the outcome is visible in the
counts: ~178 `HasStrictFDerivAt` + ~144 `HasStrictDerivAt` declarations, i.e. the anti-duplication
device is itself a ~320-lemma duplicate family.

### Why the four variants are not uniformly supported

`Analysis/Calculus/FDeriv/Basic.lean` header, verbatim:

> *"The simplifier is set up to prove automatically that some functions are differentiable, or
> differentiable at a point (but not differentiable on a set or within a set at a point, as
> checking automatically that the good domains are mapped one to the other when using composition
> is not something the simplifier can easily do)."*

So `Differentiable` and `DifferentiableAt` get `@[simp]` automation and the two relativised forms
deliberately do not. **This is the honest answer to "convenience, simp, or elaboration?" — it is
simp.** The four-way split is not a mathematical distinction being tracked; it is an automation
boundary. Two of the four variants are first-class citizens and two are manually driven, and the
lemma counts follow that split.

---

## 3. Junk values and undetermined choices

### `fderivWithin` (`FDeriv/Defs.lean:149`)

```
irreducible_def fderivWithin (f) (s) (x) : E →L[𝕜] F :=
  if HasFDerivWithinAt f (0 : E →L[𝕜] F) s x then 0
  else if h : DifferentiableWithinAt 𝕜 f s x then Classical.choose h
  else 0
```

Three separate ad-hoc decisions stacked in six lines:

1. **`Classical.choose`** — when the derivative is not unique, mathlib picks one and will never
   tell you which. This is the undetermined choice at the heart of the whole calculus library.
2. **The `if HasFDerivWithinAt f 0 s x then 0` first branch** — a hand-inserted tiebreak so that
   *if zero is among the possible derivatives, zero is the one you get*. The docstring says so:
   *"We also set it to be zero, if zero is one of possible derivatives."* This exists purely to
   make some lemmas (about constant functions, functions vanishing on `s`, isolated points) come
   out true without a uniqueness hypothesis. It is a patch on the arbitrariness of branch 1, not a
   principle.
3. **`else 0`** — the ordinary junk value when nothing is differentiable.

So `fderivWithin` is a total function whose value on a large part of its domain is (a) arbitrary,
(b) partly de-arbitraried by a special case chosen for lemma convenience. `deriv` and `derivWithin`
inherit all of this by definition, and `fderiv` is literally `fderivWithin … univ`.

### Why `UniqueDiffWithinAt` is needed at all

`Analysis/Calculus/TangentCone/Defs.lean:144`

```
structure UniqueDiffWithinAt (s : Set E) (x : E) : Prop where
  dense_tangentConeAt : Dense (Submodule.span R (tangentConeAt R s x) : Set E)
  mem_closure : x ∈ closure s
```

The diagnosis, in the library's own words (`FDeriv/Defs.lean` header): *"This choice only behaves
well along sets for which the derivative is unique, i.e., those for which the tangent directions
span a dense subset of the whole space."* If `s` is thin at `x` (say a point, or a line in the
plane), many linear maps satisfy the little-o condition, `Classical.choose` picks one, and every
equation about `fderivWithin` becomes false. `UniqueDiffWithinAt` is exactly the hypothesis under
which the arbitrary choice stops mattering.

**This is the clearest "data that should have been a proposition" in the area.** `HasFDerivWithinAt`
(a relation, possibly many-valued) is the real content; `fderivWithin` is a *function* extracted
from a relation that is not a function, and `UniqueDiffWithinAt` is the retroactive condition
under which the extraction was legitimate. The library pays for this ~469 times: that is the rough
count of `UniqueDiff…` occurrences across `Mathlib/Analysis/`, i.e. hypotheses threaded through
statements and proofs that would not exist if `fderivWithin` were not forced to be total.

Note also the second clause `mem_closure`, added with the comment *"To avoid pathologies in
dimension 0, we also require that `x` belongs to the closure of `s` (which is automatic when `E`
is not 0-dimensional)."* A second patch, conditioned on a degenerate case.

### The manifold version breaks the pattern again

`Geometry/Manifold/MFDeriv/Defs.lean:322,333`

```
mfderivWithin I I' f s x := if MDifferentiableWithinAt … then fderivWithin 𝕜 … else 0
mfderiv       I I' f   x := if MDifferentiableAt      … then fderivWithin 𝕜 … (range I) … else 0
```

Two divergences from the vector-space case: (a) `mfderiv` is **not** `mfderivWithin … univ` — it
is a separate `if`, and it calls `fderivWithin` with `range I` (not `fderiv`), because a manifold
with boundary is modelled on a subset; (b) neither carries the "prefer 0" tiebreak that
`fderivWithin` has. So the junk-value convention is **inconsistent between the two layers** of the
same library. Anything proved from the tiebreak downstairs does not transfer upstairs.

### `Filter.lim` (`Topology/Defs/Filter.lean:247`)

```
noncomputable def Filter.lim [Nonempty X] (f : Filter X) : X := Classical.epsilon fun x => f ≤ 𝓝 x
noncomputable def Filter.limUnder [Nonempty X] (f : Filter α) (g : α → X) : X := lim (f.map g)
```

Same disease, worse: `Classical.epsilon` with a `Nonempty` instance dragged in as an artifact of
totality (the instance is needed *only* to have something to return, and it has nothing to do with
limits). And in a non-Hausdorff space the limit genuinely is not unique, so this is a second
undetermined choice.

The interesting evidence is the **usage**: roughly **19 declaration names** mention `limUnder`,
against ~2557 mentioning `Tendsto`. Mathlib essentially does not use its own `lim`. It is a
concession to notation, kept alive by a handful of files (removable singularities, Polish spaces,
covering-differentiation). **This is the healthiest data point in the whole chapter:** the
relational formulation won, and the functional one withered to a rounding error. Compare
`fderiv`/`deriv`, where the functional form did *not* wither (~1000 and ~500 names) because you
cannot state `deriv (fun x ↦ sin x) = cos` relationally without extra machinery.

---

## 4. Filters, and whether they actually eliminate the explosion

`Order/Filter/Defs.lean:321` `def Tendsto f l₁ l₂ := map f l₁ ≤ l₂`, and
`Topology/Defs/Filter.lean:138` `def nhdsWithin x s := 𝓝 x ⊓ 𝓟 s`. Note `nhds` itself is
`irreducible_def` (line 130) — again an elaboration decision baked into the definition layer.

`𝓝[≠]`, `𝓝[≥]`, `𝓝[≤]`, `𝓝[>]`, `𝓝[<]` (lines 144-158) are **pure notation** — `notation3`
abbreviations for `nhdsWithin x sᶜ`, `nhdsWithin x (Ici x)`, etc. No new definitions, no new
lemma families of their own. **This is the design working.** The one-sided-limit zoo that a
conventional development would need (left limits, right limits, punctured limits, one-sided
derivatives) costs mathlib five notation lines instead of five predicate families. It is the
strongest evidence in this area that the filter formulation genuinely collapses variants rather
than relocating them.

So: **the filter language eliminates the explosion along the "which approach direction" axis
completely, and fails to eliminate it along the "which locality wrapper" axis entirely.** The
reason is asymmetric and, on the evidence above, not mathematical:

- Direction-variants stay anonymous, so they cost nothing.
- Locality-variants got *names*, and once a notion has a name it gets a namespace, dot-notation
  lemmas, a `fun_prop` attribute, `simp` support, and then a full lemma family per name. The
  `ContinuousWithinAt.tendsto` docstring (*"so that `ContinuousWithinAt.comp` will have a
  different meaning"* than `Filter.Tendsto.comp`) is the mechanism stated explicitly by the
  authors.

**Speculation, clearly labelled:** the deeper driver is that Lean 4 dot-notation and `fun_prop`
are keyed on the *head symbol* of a proposition. A bare `Tendsto f (𝓝[s] x) (𝓝 (f x))` has head
`Tendsto`, so every continuity fact would compete in one flat namespace and the automation could
not discriminate. Naming the four variants buys four namespaces and four automation buckets. If
that is right, the variant explosion is not a mathematical artifact at all — it is a *name
resolution* artifact, and a language with better-targeted elaboration would need exactly one
definition. I found the `ContinuousWithinAt.comp` docstring and the `Continuous`-as-structure
docstring supporting the first half of this; I did **not** find any source statement confirming
the `fun_prop` half, so that part is a guess.

---

## 5. The second, parallel vocabulary: sequences

`Topology/Defs/Sequences.lean` defines a whole shadow language over `ℕ → X`:

```
seqClosure s     := { a | ∃ x : ℕ → X, (∀ n, x n ∈ s) ∧ Tendsto x atTop (𝓝 a) }
IsSeqClosed s    := ∀ ⦃x⦄ ⦃p⦄, (∀ n, x n ∈ s) → Tendsto x atTop (𝓝 p) → p ∈ s
SeqContinuous f  := ∀ ⦃x⦄ ⦃p⦄, Tendsto x atTop (𝓝 p) → Tendsto (f ∘ x) atTop (𝓝 (f p))
IsSeqCompact s   := ∀ ⦃x⦄, (∀ n, x n ∈ s) → ∃ a ∈ s, ∃ φ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)
class FrechetUrysohnSpace : closure s ⊆ seqClosure s
class SequentialSpace     : ∀ s, IsSeqClosed s → IsClosed s
```

and bridges gated on hypotheses (`Topology/Sequences.lean`):

- `FirstCountableTopology.frechetUrysohnSpace` (line 148) — countability gate.
- `FrechetUrysohnSpace.to_sequentialSpace` (line 154) — strictly weaker class below a stronger one.
- `tendsto_nhds_iff_seq_tendsto` (line 119), needs `[FrechetUrysohnSpace]`.
- `continuous_iff_seqContinuous` (line 222), needs `[SequentialSpace]`.
- `IsSeqCompact.isCompact` (line 406) / `isCompact_iff_isSeqCompact` (line 413), needs a uniform
  space with countably generated uniformity.

Observations:

- **This vocabulary is deliberately kept small.** ~3 names mention `SeqContinuous`, ~5
  `seqClosure`, ~7 `IsSeqClosed`. It is a bridge layer, not a parallel development, and there is
  no `SeqContinuousAt` / `SeqContinuousWithinAt` / `SeqContinuousOn`. Contrast the 4481 names
  in the filter-side continuity world. So the sequential vocabulary is the *opposite* failure mode
  from §1-2: it is not over-replicated, it is *under*-developed, and the four-way split stops dead
  at the language boundary.
- **The classes are a stack of near-duplicates.** `FrechetUrysohnSpace` and `SequentialSpace` say
  almost the same thing at two strengths, and the docstring for `FrechetUrysohnSpace` shows the
  fingerprint of a design compromise: *"Since one of the inclusions is trivial, we require only
  the non-trivial one in the definition."* — the class is asymmetric on purpose, so `closure s =
  seqClosure s` becomes a lemma rather than the definition.
- **`ℕ` is the arbitrary primitive here.** Nets (indexed by an arbitrary directed set) would be
  the symmetric choice and would need no countability gates at all; filters are the point-free
  version of nets and are what mathlib actually chose. Sequences are the *third* formulation,
  kept because classical analysis is written in it and because `ℕ` is computable-ish and easy to
  produce. Every countability hypothesis in the list above is the toll for that choice.

---

## 6. Summary of the findings, by category

**Arbitrary primitive choices**
- `Continuous` is open-preimage-primitive while its three relatives are filter-primitive, and the
  stated reason is "so that it is not unfolded by Lean" — a performance choice fossilised into the
  definition layer. Same for `nhds` being `irreducible_def` and `fderivWithin`/`fderiv` being
  `irreducible_def`.
- On the predicate side, `HasFDerivAt` and `HasFDerivWithinAt` are *siblings* under
  `HasFDerivAtFilter`; on the data side, `fderiv` *is* `fderivWithin … univ`. Two opposite
  general/special relationships in one theory.
- `mfderiv` is not `mfderivWithin … univ`, and has a different junk convention from `fderivWithin`.
- `ℕ` as the index type for the sequential vocabulary, where a directed set (nets) or a filter
  would be choice-free.

**Missing duals**
- `𝓝ˢ` / `nhdsSetWithin` exist but there is no set-based continuity family to match the
  point-based one.
- `SeqContinuous` has no `At`/`WithinAt`/`On` variants at all; the four-way split simply does not
  cross into the sequential language.
- The "prefer 0" tiebreak exists in `fderivWithin` and not in `mfderivWithin`.

**Duplication a uniform design would not need**
- ~170 continuity statements written out four times; ~165 more written two or three times;
  semicontinuity and equicontinuity replicate the same split inside themselves.
- 68 stems appearing in all four of `HasFDerivAt`/`HasFDerivWithinAt`/`HasDerivAt`/
  `HasDerivWithinAt`; 18 separate declarations for "derivative of a sum" once manifolds are
  counted.
- ~320 `HasStrict*` declarations, a family introduced explicitly *to avoid* duplication.
- The library says it itself: *"Most of the theorems are direct restatements of the corresponding
  theorems for Fréchet derivatives."*

**Data that should be a proposition (or vice versa)**
- `fderivWithin` / `fderiv` / `derivWithin` / `deriv` / `mfderiv` / `Filter.lim` / `limUnder` are
  all functions extracted by choice from relations that are not functional. `UniqueDiffWithinAt`
  and `UniqueDiffOn` are the retroactive licence for the extraction, threaded through ~469
  occurrences in `Mathlib/Analysis/`.
- `Filter.lim` shows what happens when the relational form is enough: ~19 uses vs ~2557 for
  `Tendsto`. The functional form survives in calculus only because you want to *write down* the
  answer (`deriv sin = cos`).
- `ContinuousOn` is arguably the reverse: it is a bundled `∀ x ∈ s` that carries ~741 names for
  something the reader could always unfold, and it exists to own a namespace.

**Why each happened (with confidence levels)**
- *Documented, high confidence:* `Continuous` as a structure = elaboration control. Named
  variants = dot-notation namespacing (`ContinuousWithinAt.comp` vs `Filter.Tendsto.comp`).
  Uneven `simp` support across the four differentiability variants = explicit design decision in
  the `FDeriv/Basic.lean` header. `HasStrict*` = avoiding a two-fold proof duplication.
  `fderivWithin`'s zero-tiebreak = making lemmas true without uniqueness hypotheses.
  `UniqueDiffWithinAt.mem_closure` = patching dimension-0 pathology.
- *Speculation, not confirmed in source:* that `fun_prop`'s head-symbol dispatch is the deeper
  reason the four names exist; that `irreducible_def` on `fderivWithin` is why the data side could
  afford the `univ` unfolding where the predicate side could not. Both are guesses consistent with
  the evidence, not findings.

**Loose end worth a second pass (not investigated here):** the `FDeriv/Defs.lean` header docstring
is factually wrong about how `HasFDerivAt` is defined. Whether the definition was changed and the
docstring left behind, or the docstring was always aspirational, would need `git log` on mathlib
proper and might say something about how these designs drift.
