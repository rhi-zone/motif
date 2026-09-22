# Collections in mathlib: where the asymmetry comes from

Study, not a proposal. Every claim below is cited to a file+line read directly from the
checkout; anything not read from source is marked **[speculation]**.

Source: `langlands/.lake/packages/mathlib`, revision `520045ab14e26149ee970e2e617ca04b09bde5d6`
(2026-07-23). Paths below are relative to that checkout's `Mathlib/` directory.
Counts are `grep` counts over `Mathlib/**/*.lean` and are approximate by construction
(they match declaration headers, so they undercount multi-line signatures and overcount
nothing).

---

## 0. Summary of the root causes

Reading the source, the collections mess is not one mistake repeated. It resolves into
five distinct generators, each of which produces a different flavour of duplication:

1. **Two orthogonal axes got collapsed into one tower.** "How much structure does the
   container remember" (order / multiplicity / neither) and "is the container data or a
   predicate" are independent questions. mathlib has one linear chain
   `List → Multiset → Finset → Set` that mixes both, so every operation gets
   re-implemented at each rung.
2. **Decidability is a *parameter of definitions*, not of proofs.** `DecidableEq` and
   `DecidablePred` appear in the signatures of `Finset.image`, `filter`, `union`,
   `insert`, `erase`, `biUnion`. This is not a cosmetic wart — it *destroys algebraic
   structure*: `Finset` cannot be a lawful `Functor`/`Monad` without assuming
   classical logic globally (§3.1). That is the single most load-bearing finding here.
3. **Junk values instead of total codomains.** `Nat.card = 0` and `Set.ncard = 0` on
   infinite input, because a dependently-typed `Finite.card` hit "motive is not type
   correct" (§2.2). The cost is a finiteness hypothesis on essentially every downstream
   lemma, plus a tactic (`toFinite_tac`) whose job is to hide that hypothesis.
4. **Elaboration and instance-search pressure leaking into the mathematics.** At least
   two design decisions in `Set` are documented as being made *to help the unifier*,
   not for mathematical reasons (§5.3). `Infinite` exists as a class only so instance
   search can find `¬Finite` (§4.4).
5. **`∈` is a notation class with no laws**, so nothing is ever shared through it. Every
   `mem_*` lemma is restated per container and per subobject (§5.1).

The rest of the document is the evidence.

---

## 1. The container ladder and its measured duplication

### 1.1 The definitions

- `Set α := α → Prop` — `Data/Set/Defs.lean:50`
- `Multiset α := Quotient (List.isSetoid α)` — `Data/Multiset/Defs.lean:70`
- `Finset α` is a structure `{ val : Multiset α, nodup : Nodup val }` —
  `Data/Finset/Defs.lean:75`
- `Finsupp α M` is a structure `{ support : Finset α, toFun : α → M, mem_support_toFun }` —
  `Data/Finsupp/Defs.lean:88`

So three of the four are built on `List`, and `Set` is built on nothing — it is a
different kind of object entirely (a predicate) that has been slotted into the same
"container" mental category.

### 1.2 Size of the duplication

Declarations (`theorem`/`lemma` headers) inside each `Data/<X>` subtree:

| namespace | files | lines | theorems/lemmas |
|---|---|---|---|
| `Data/List` | 65 | 15269 | 1846 |
| `Data/Multiset` | 30 | 6384 | 885 |
| `Data/Finset` | 56 | 14580 | 2243 |
| `Data/Set` | 55 | 17278 | 2862 |
| `Data/Finsupp` | 29 | 6523 | 661 |
| `Data/Fintype` | 28 | 4709 | 408 |
| `Data/Finite` | 8 | 688 | — |

Distinct *unqualified* lemma names shared between namespaces (i.e. literally the same
name proved in two places):

- `Finset` / `Set`: **408**
- `Finset` / `Multiset`: **204**
- `List` / `Multiset`: **99**
- `Finset` / `List`: **69**

Representative shared `Finset`/`Set` names: `card_empty`, `card_image_of_injective`,
`card_le_card`, `card_lt_card`, `card_singleton`, `coe_image`, `coe_subset`,
`disjoint_left`, `disjoint_right`, `empty_subset`, `eq_empty_or_nonempty`, `ext`,
`ext_iff`, `biUnion_insert`, `biUnion_singleton`, `exists_min_image`, `exists_max_image`,
`forall_mem_image`.

Even the *file layout* is duplicated. Files present in both `Data/Finset/` and
`Data/Multiset/`: `Basic`, `Dedup`, `Defs`, `Filter`, `Fold`, `Functor`, `Interval`,
`NatAntidiagonal`, `Pairwise`, `Pi`, `Powerset`, `Range`, `Sort`, `Sum`, `Sym` (15 files).
Present in `List` ∩ `Multiset` ∩ `Finset`: `Basic`, `Dedup`, `Defs`, `Fold`,
`NatAntidiagonal`, `Pairwise`, `Pi`, `Range`, `Sort`, `Sym` (10 files).

### 1.3 Exhibit: "cardinality is monotone", stated six times

The same mathematical fact appears as six separate declarations with three different
shapes of hypothesis:

- `Multiset.card_le_card (h : s ≤ t)` — `Data/Multiset/Defs.lean:228`
- `Finset.card_le_card : s ⊆ t → #s ≤ #t` — `Data/Finset/Card.lean:66`
- `Set.encard_le_encard (h : s ⊆ t)` — `Data/Set/Card.lean:188` (no finiteness needed)
- `Set.ncard_le_ncard (hst) (ht : t.Finite := by toFinite_tac)` — `Data/Set/Card.lean:657`
  (finiteness needed *only because of the junk value*)
- `Set.card_le_card {s t} [Fintype s] [Fintype t] (hsub : s ⊆ t)` —
  `Data/Set/Finite/Basic.lean:801` — a *second* one on `Set`, keyed on `Fintype` instead
- `Ordinal.card_le_card` — `SetTheory/Ordinal/Basic.lean:626`

`Set` alone carries three of them.

### 1.4 Exhibit: "the image of a map", four names for one concept

- `List.map` (core)
- `Multiset.map` — lifted through the quotient
- `Finset.map (f : α ↪ β)` — `Data/Finset/Image.lean:55`, no `DecidableEq`, keeps the
  `Nodup` proof by composing with injectivity
- `Finset.image (f : α → β) [DecidableEq β]` — `Data/Finset/Image.lean:270`, defined as
  `(s.1.map f).toFinset`, i.e. map-then-dedup
- `Set.image` — `Data/Set/Defs.lean:261`

`Finset` has **both** `map` and `image` for the same operation, differing only in which
side condition you pay (injectivity vs decidable equality). They even prove *the same
statement*:

- `Finset.mem_map : b ∈ s.map f ↔ ∃ a ∈ s, f a = b` (`Image.lean:69`)
- `Finset.mem_image : b ∈ s.image f ↔ ∃ a ∈ s, f a = b` (`Image.lean:283`)

and then each carries its own lemma family: 29 `map_*` lemmas and 35 `image_*` lemmas in
that one file.

The same split recurs for the monadic join, under four names: `List.flatMap`,
`Multiset.bind` (`Data/Multiset/Bind.lean:112`), `Finset.biUnion`
(`Data/Finset/Union.lean:192`), `Set.iUnion`/`sUnion` (`Order/SetNotation.lean:165,150`).

### 1.5 The ladder has holes, not just duplicates

Not every rung implements every operation, and the gaps are not symmetric:

- **`Set` has no `filter`.** `{x ∈ s | p x}` routes through the generic `Sep` notation
  class instead of a bespoke definition, while `List`, `Multiset` (~26 lemmas) and
  `Finset` (~20 lemmas) each have one.
- **`Set` has no `sum`/`prod`.** The nearest thing is `finsum`/`finprod`
  (`Algebra/BigOperators/Finprod.lean:103`), which has a different shape entirely — it
  folds over a *function's* support, not over a set argument.
- **`Multiset.union` is not concatenation**: `union s t := s - t + t`
  (`Data/Multiset/UnionInter.lean:45`), i.e. multiplicity-aware max. So `∪` means three
  different things down the ladder (max-multiplicity, dedup-append, predicate-or).
- `Finset` names it `biUnion`, `Multiset` names it `bind`, `List` names it `flatMap`,
  `Set` names it `iUnion`/`sUnion`. Four names, one concept.

mathlib has already flagged one of these as redundant. `Data/Finset/Lattice/Union.lean`'s
module doc, in full:

> # Relating `Finset.biUnion` with lattice operations
>
> This file shows `Finset.biUnion` could alternatively be defined in terms of `Finset.sup`.
>
> ## TODO
>
> Remove `Finset.biUnion` in favour of `Finset.sup`.

An entire file whose purpose is to document that one of two definitions is unnecessary.

### 1.6 Which direction costs what

- **Down (forgetting):** free. `Finset.val` is a field projection; `Finset → Set` is a
  `SetLike` coercion.
- **Up (adding a `Nodup` proof):** needs `[DecidableEq α]`. `Multiset.toFinset` /
  `List.toFinset` (`Data/Finset/Dedup.lean:50,105`).
- **Out of the quotient:** needs choice. `Multiset.toList` is
  **`noncomputable def toList (s : Multiset α) := s.out`**
  (`Data/Multiset/Basic.lean:33`), with the docstring "Produces a list of the elements in
  the multiset using choice" — there is no canonical list for a multiset, so the
  quotient is genuinely one-way.

### 1.7 Quotient-lifting boilerplate

`Multiset.powerset` cannot be defined directly. The file defines `powersetAux`
(`Data/Multiset/Powerset.lean:30`) *and* `powersetAux'` (line 42) on `List`, proves them
equivalent, and only then lifts (line 76) — and repeats the whole pattern for
`powersetCardAux` (line 191) / `powersetCard` (line 241). This is pure cost of the
quotient encoding, paid per operation.

The delegation chain for a single lemma shows exactly where sharing stops:

- `Multiset.mem_map` (`Data/Multiset/MapFold.lean:102`) — one line, `Quot.inductionOn s fun _l => List.mem_map`
- `Finset.mem_map` (`Data/Finset/Image.lean:69`) — one line, `Multiset.mem_map`
- `Set.mem_image` (`Data/Set/Operations.lean:136`) — `Iff.rfl`, but against an *entirely
  separate* definition. Nothing is shared with the three rungs below it.

Three rungs delegate for free and the fourth restarts from scratch. `Set` is in the tower
by analogy, not by construction.

### 1.8 `Finsupp`: redundant data carried as a field

`Finsupp` stores `support : Finset α` alongside `toFun`, with `mem_support_toFun` asserting
they agree (`Data/Finsupp/Defs.lean:88-95`). The support is therefore *determined* by
`toFun` — and mathlib proves this by providing `Finsupp.ofSupportFinite`
(`Data/Finsupp/Defs.lean:274`), which builds the `Finsupp` from just the function plus a
finiteness proof. It is marked **`noncomputable`**: the field is redundant classically, and
exists as data only to preserve computability.

Then `Finsupp` re-derives the big-operator API again: `Finsupp.prod f g := ∏ a ∈ f.support, g a (f a)`
(`Algebra/BigOperators/Finsupp/Basic.lean:48`), plus `Finsupp.mapDomain`
(`Data/Finsupp/Basic.lean:268`) as yet another `image`.

---

## 2. The cardinality zoo

### 2.1 What is actually primitive

Tracing the definitions, there are only **two** genuinely independent notions, plus
projections:

Computable chain (all one thing, counting a list):
- `List.length` → `Multiset.card := Quot.lift length` (`Data/Multiset/Defs.lean:222`)
- `Finset.card s := Multiset.card s.1` (`Data/Finset/Card.lean:47`)
- `Fintype.card α := (univ : Finset α).card` (`Data/Fintype/Card.lean:40`)

Classical notion, with two lossy truncations:
- `Cardinal.mk` — quotient of `Type u` by bijection (`SetTheory/Cardinal/Defs.lean:87`)
- `Nat.card α := toNat (mk α)` (`SetTheory/Cardinal/Finite.lean:41`) — **0** if infinite
- `ENat.card α := toENat (mk α)` (`SetTheory/Cardinal/Finite.lean:280`) — **⊤** if infinite
- `Set.encard s := ENat.card ↥s` (`Data/Set/Card.lean:67`)
- `Set.ncard s := ENat.toNat s.encard` (`Data/Set/Card.lean:615`)

And `Set.ncard` is *definitionally* `Nat.card` of the coercion — `Set.Nat.card_coe_set_eq`
is proved by `rfl` (`Data/Set/Card.lean:629`). So `Data/Set/Card.lean` — **1436 lines, 238
declarations** — is a wrapper library around something that is already `rfl`-equal to an
existing definition.

### 2.2 The junk value is documented, and so is why

`SetTheory/Cardinal/NatCard.lean:15-20` says it outright:

> This function has the "junk value" of `0` for infinite types [...] (Note: we could have
> defined a `Finite.card` that required you to supply a `Finite` instance, but (a) the
> function would be `noncomputable` anyway so there is no need to supply the instance and
> (b) the function would have a more complicated dependent type that easily leads to
> "motive not type correct" errors.)

That is the answer to "where does this asymmetry come from": **the well-typed version was
rejected because dependent elimination is awkward in Lean**. The mathematics did not ask
for a junk value; the elaborator did.

`Data/Set/Card.lean:41-57` (its own "Implementation Notes") is equally explicit:

> The theorems in this file are very similar to those in `Mathlib/Data/Finset/Card.lean`,
> but with `Set` operations instead of `Finset`. [...] to allow for a refactor that removes
> or modifies `Set.ncard` in the future.
>
> Nearly all the theorems for `Set.ncard` require finiteness of one or more of their
> arguments. We provide this assumption with a default argument of the form
> `(hs : s.Finite := by toFinite_tac)` [...]
>
> A few of the theorems, such as `ncard_union_le` do not require finiteness arguments;
> they are true by coincidence due to junk values.

"True by coincidence due to junk values" is the sharpest single sentence in the corpus for
this study. It says: some lemmas in mathlib are true for reasons unrelated to the
mathematics they appear to state.

The cost is measurable: `toFinite_tac` — a tactic that exists solely to discharge
finiteness side-conditions introduced by the junk convention — appears ~80 times.
`encard`/`ENat.card`, being total, need none of this.

### 2.3 Bridge lemmas

Because the computable and classical families are different objects that happen to agree,
there is a permanent translation layer. Approximate counts:

- `card_eq_fintype_card` family: ~168 uses
- `Fintype.card_eq_nat_card`: ~34 uses
- `Nat.card_coe_set_eq` / `ncard_coe_Finset` family: ~64 uses
- `encard_eq_coe` / `encard_coe`: ~25 uses

### 2.4 The instance-identity wart, verbatim

`SetTheory/Cardinal/Finite.lean:48-51`:

```
/-- Because this theorem takes `Fintype α` as a non-instance argument, it can be used in particular
when `Fintype.card` ends up with different instance than the one found by inference -/
theorem _root_.Fintype.card_eq_nat_card {_ : Fintype α} : Fintype.card α = Nat.card α
```

`Fintype α` *is* a subsingleton (`Fintype.subsingleton`, `Data/Fintype/Defs.lean:258`), so
two instances are provably equal — but not *definitionally* equal, and instance search can
find different ones in different places. A lemma exists purely to repair that. This is
data-that-should-be-a-proposition: `Fintype` is `Finset` data (`elems` + `complete`,
`Data/Fintype/Defs.lean:57`) where only its existence ever matters mathematically.

### 2.5 Summation duplicates the same way

Six ways to add things up, each with its own API:
`List.sum`, `Multiset.sum` (`foldr`, `Algebra/BigOperators/Group/Multiset/Defs.lean:43`),
`Finset.sum` (`(s.1.map f).prod`, `Algebra/BigOperators/Group/Finset/Defs.lean:68`),
`Finsupp.sum`, `finsum` (`Algebra/BigOperators/Finprod.lean:103`, noncomputable,
junk value 0 on infinite support), and `tsum` (~348 lemmas).
`finprod`/`finsum` carry ~174/~48 lemmas of their own.

Separately: the multiplicative/additive duplication is not solved structurally at all — it
is solved by a code generator. `to_additive` appears **16273** times.

---

## 3. Decidability

### 3.1 The structural cost: `Finset` is not a functor

This is the headline. `Data/Finset/Functor.lean:19-23`:

> Currently, all instances are classical because the functor classes want to run over all
> types. If instead we could state that a functor is lawful/applicative/traversable...
> between two given types, then we could provide the instances for types with decidable
> equality.

and line 38-41:

> Because `Finset.image` requires a `DecidableEq` instance for the target type, we can only
> construct `Functor Finset` when working classically.

The instance is declared under `variable {α β : Type u} [∀ P, Decidable P]` — i.e. global
excluded middle as a typeclass assumption. `List`, `Multiset` and `Set` are all functors
for free. `Finset` is not, purely because a *computability* concern was encoded as a
*signature* constraint. Relatedly, `Data/Finset/Union.lean:190` records that `biUnion`
"was formerly `bind` due to the monad structure on types with `DecidableEq`" — the monad
structure was lost and the name changed to match.

### 3.2 How widespread the leak is

Across `Mathlib/**/*.lean` (8264 files):

- files mentioning `DecidableEq`: **1093**
- occurrences of `DecidableEq`: **~4622**
- `DecidablePred`: ~806
- files with `open (scoped) Classical`: **310**
- `Classical.dec*` occurrences: ~326

Defs that take decidability as a hypothesis rather than a proof obligation:
`Finset.filter` (`Data/Finset/Filter.lean:52`), `Finset.erase` (`Erase.lean:45`),
`Finset.image` (`Image.lean:267`), `Finset.union` (`Union.lean:97`),
`Finset.insert` (`Insert.lean:345`), `Multiset.toFinset` / `List.toFinset`
(`Data/Finset/Dedup.lean:46,100`).

Note the direction: going *up* the ladder (`List → Finset`) needs `DecidableEq`; going
*down* (`Finset.val`, `Finset.toSet`) is free. The ladder is not an isomorphism-in-disguise,
it is genuinely lossy in one direction and gated in the other.

### 3.3 The instance diamond

Root cause is in core: `instance (p : Prop) : Subsingleton (Decidable p)` gives only
*propositional* equality of instances. `Finset.filter` unfolds against the concrete
instance term, so two syntactically different instances yield syntactically different
terms. mathlib's repair is a single lemma, `Finset.filter_congr_decidable`
(`Data/Finset/Filter.lean:144`), whose comment says: "We can replace an application of
filter where the decidability is inferred in 'the wrong way'."

Worth being precise here: I looked for a *pile* of such plumbing lemmas and did not find
one — this congr lemma is close to a one-off, plus ~7 ad-hoc `Subsingleton.elim` uses on
decidability instances (e.g. `RingTheory/MvPowerSeries/Inverse.lean:81`,
`LinearAlgebra/Multilinear/Basic.lean:423`). The cost of the diamond is mostly paid in
scattered proof friction, not in a named API. **[speculation]** the low count probably
reflects that authors reach for `classical` (~2934 uses) to avoid the situation entirely,
rather than that the problem is rare.

### 3.4 A comment that names the leak directly

`Algebra/BigOperators/Finprod.lean:97-98`:

> Note: we use classical logic only for these definitions, to ensure that we do not write
> lemmas with `Classical.dec` in their statement.

An explicit acknowledgement that decidability otherwise leaks into *statements* — and that
the workaround is a per-definition discipline, not a structural fix.

---

## 4. Finiteness: three notions where one would do

### 4.1 The definitions

- `Fintype α` — a `class` carrying **data**: `elems : Finset α` plus `complete`
  (`Data/Fintype/Defs.lean:57`)
- `Finite α` — `class inductive Finite (α : Sort*) : Prop | intro {n} : α ≃ Fin n → Finite _`
  (`Data/Finite/Defs.lean:101`)
- `Set.Finite s := Finite ↥s` (`Data/Finite/Defs.lean:185`) — so `Set.Finite` is *derived*,
  a predicate applied to the coerced subtype…

…and yet it gets a whole subtree of its own: `Data/Set/Finite/` is 7 files, **245
declarations**. The derivation is definitional but the API is not shared.

### 4.2 Why `Finite` isn't `Nonempty (Fintype α)`

`Data/Finite/Defs.lean:42-44` states the reason: `Fintype` requires `α : Type*` while
`Finite` works on `Sort*`, so `Finite` also applies to `Prop`s. The two are logically
equivalent (`finite_iff_nonempty_fintype`, `Data/Fintype/EquivFin.lean:173`) but
deliberately not defeq. **This is a real mathematical reason**, unlike most of the others in
this document — a universe-polymorphism constraint, not an elaborator artifact. Worth
noting because it is the one place where the duplication is earned.

### 4.3 The split is maintained by *style rule*, not by structure

`Data/Finite/Defs.lean` (module doc):

> Theorems should use `Finite` instead of `Fintype`, unless definitions in the theorem
> statement require `Fintype`. Definitions should prefer `Finite` as well, unless it is
> important that the definitions are meant to be computable in the reduction or `#eval`
> sense.

A convention in prose is what holds the two apart. Counts: ~90 `Fintype` instance
declarations vs ~55 `Finite` ones, so both populations are actively maintained.

Conversion is asymmetric and the asymmetry is intentional. `Finite → Fintype` is
`Fintype.ofFinite` (`Data/Fintype/EquivFin.lean:179`), **noncomputable**, via
`Classical.choice`, and explicitly *not* an instance — its docstring says so, "because we
want `Fintype` instances to be useful for computations". `Fintype → Finite` is free
(`Finite.of_fintype`, line 170). `Set.Finite.fintype` and `Set.Finite.toFinset`
(`Data/Set/Finite/Basic.lean:71,75`) are both noncomputable for the same reason.

### 4.4 `Infinite` is a class that wraps a negation

`Data/Finite/Defs.lean:134`:

```
class Infinite (α : Sort*) : Prop where
  not_finite : ¬Finite α
```

It carries no information beyond `¬Finite α` — `not_finite_iff_infinite` (line 138) is the
one-line bridge. It exists as a separate class solely so typeclass *search* can key on it.
~38 `Infinite` instances are declared, and ~50 lemmas exist bridging the two spellings.

---

## 5. The Subtype / Set / predicate triangle, and `Membership`

### 5.1 `Membership` is a bare notation class

Core, `Init/Prelude.lean:1745`:

```
class Membership (α : outParam (Type u)) (γ : Type v) where
  mem : γ → α → Prop
```

**No laws.** Nothing can be proved about `∈` generically. Measured consequence: there are
**45** `Membership` instance declarations across
`List`, `Multiset`, `Finset`, `Set`, `Sym`, `Sym2`, `Cycle`, `Seq`, `Stream'`,
`Computation`, `WSeq`, `Part`, `Semiquot`, `Finmap`, `AList`, `Ordnode`, `Language`,
`Ultrafilter`, `PSet`, `Class`, `Lists`, `Box`, `Sphere`, `Prepartition`, … — and only
**~10** places in all of mathlib abstract over `[Membership …]` at all (e.g.
`Logic/Basic.lean:447` `forall_mem_comm`, `Data/Set/CoeSort.lean:42` `elem_mem`).

`∈` shares a symbol and shares nothing else.

The measurable result: `mem_map` is declared **~50 times**. Across
`Data/Finset/Image.lean:69`, `Data/Multiset/MapFold.lean:102`, `Data/Sym/Basic.lean:344`,
`Data/Sym/Sym2.lean:404`, `Data/Option/Basic.lean:48`, `Data/Seq/Basic.lean:394`,
`Data/Stream/Init.lean:166`, `Data/List/Cycle.lean:650`, `Order/Filter/Map.lean:54`,
`SetTheory/ZFC/Basic.lean:743`, and ~25 subobject types. For the subobject family the
statements are *character-for-character identical* —
`y ∈ map f S ↔ ∃ x ∈ S, f x = y` — and many are proved by `Iff.rfl`:
`Submonoid` (`Algebra/Group/Submonoid/Operations.lean:224`),
`Subgroup` (`Algebra/Group/Subgroup/Map.lean:128`),
`Subring` (`Algebra/Ring/Subring/Basic.lean:204`),
`Subsemiring` (`Algebra/Ring/Subsemiring/Basic.lean:125`),
`Subfield`, `Subalgebra`, `StarSubalgebra`, `NonUnitalSubalgebra`, `Subsemigroup`,
`LieSubalgebra`, `LieSubmodule`, `Submodule`, `IntermediateField`, `Sublattice`,
`CompleteSublattice`, `BooleanSubalgebra`, `ConvexCone`, `PointedCone`, `ProperCone`,
`AffineSubspace`, `Substructure`, `NonUnitalSubring`, `NonUnitalSubsemiring`,
`FractionalIdeal`, `Opens`.

### 5.2 `SetLike` factors out the coercion, not the API

`Data/SetLike/Basic.lean:106`:

```
class SetLike (A : Type*) (B : outParam Type*) where
  protected coe : A → Set B
  coe_injective : Function.Injective coe
```

~62 `instance : SetLike` declarations (`Subgroup`, `Submonoid`, `Submodule`, `Subring`,
`Subfield`, `Subalgebra`, `Sublattice`, `Sylow`, `ValuationSubring`, `UpperSet`,
`YoungDiagram`, `VonNeumannAlgebra`, `TwoSidedIdeal`, `ZFSet`, …).

`SetLike` derives the `Membership` instance and the `CoeSort` — so it is the same
coercion-stacking pattern as `Set.Elem`, one level up. But the file's own worked example
(`Data/SetLike/Basic.lean:35-66`) ships a *ritual* that every new subobject must hand-write:
its own `copy` definition, `coe_copy`, `copy_eq`, and `mem_carrier`. That boilerplate is
presented as expected per-type work, not as something the class provides.

The file also records the road not taken (`Data/SetLike/Basic.lean:69-73`):

> An alternative to `SetLike` could have been an extensional `Membership` typeclass:
> `class ExtMembership (α) (β) extends Membership α β where ext_iff : ∀ {s t}, s = t ↔ ∀ x, x ∈ s ↔ x ∈ t`
> While this is equivalent, `SetLike` conveniently uses a carrier set projection directly.

That is the counterfactual for §5.1 stated in mathlib's own words: a lawful `Membership`
was on the table and was passed over for convenience. The stated reason is convenience,
not correctness — an undetermined choice in exactly the sense this study is hunting.

What `SetLike` does *not* give you is the operations, so each subobject re-derives them.
Counts of the same name restated across subobject types:

| lemma | restatements |
|---|---|
| `coe_mk` | ~165 |
| `map_map` | ~92 |
| `coe_injective` | ~69 |
| `ext_iff` | ~43 |
| `mem_mk` | ~39 |
| `mem_comap` | ~34 |
| `map_sup` | ~30 |
| `map_bot` | ~27 |
| **`gc_map_comap`** | **~25** |
| `mk_le_mk` | ~25 |
| `map_mono` | ~23 |
| `closure_induction` | ~17 |
| `mem_closure` | ~16 |
| `subset_closure` | ~15 |
| `closure_mono` / `closure_le` / `closure_iUnion` | ~14 each |

`gc_map_comap` is the striking one: the Galois connection between image and preimage of a
subobject is a single categorical fact, proved from scratch **25 times**. Likewise the
whole `closure` adjunction (`closure_le`, `subset_closure`, `closure_mono`,
`closure_induction`, `closure_iUnion`) is re-instantiated per subobject rather than derived
once from "`carrier` is a closure operator on `Set α`".

### 5.3 Two encodings of the same object, bridged by `rfl` lemmas

`Set` is simultaneously a predicate type with its own operations *and* a
`CompleteAtomicBooleanAlgebra` (`Data/Set/BooleanAlgebra.lean:32`). Both spellings exist,
so bridge lemmas exist, all proved by `rfl`:

- `Set.top_eq_univ`, `Set.bot_eq_empty`, `Set.sup_eq_union`, `Set.inf_eq_inter`
  (`Data/Set/Basic.lean:90,94,98,102`)
- `sSup_eq_sUnion`, `sInf_eq_sInter`, `iSup_eq_iUnion`, `iInf_eq_iInter`
  (`Order/SetNotation.lean:251,255,259,263`)
- the `Finset` copies: `Finset.sup_eq_union`, `Finset.inf_eq_inter`, `Finset.sup_eq_union'`,
  `Finset.inf_eq_inter'` (`Data/Finset/Lattice/Basic.lean:78,82,86,90`),
  `Finset.le_eq_subset`, `Finset.le_iff_subset` (`Data/Finset/Defs.lean:244,252`)

And the choice between spellings was made for the *elaborator*. `Data/Set/Defs.lean:87-89`:

> We introduce `≤` before `⊆` to help the unifier when applying lattice theorems to subset
> hypotheses.

with `Set.Subset` itself carrying:

> Note that you should **not** use this definition directly, but instead write `s ⊆ t`.

`Set.le_eq_subset` is now marked `@[deprecated "This is now a syntactic equality" (since := "2026-05-24"), nolint synTaut]` (`Data/Set/Basic.lean:104-106`), and the `Set`
definition itself carries `@[use_set_notation_for_order]` (`Data/Set/Defs.lean:49`, the
same attribute appears on `Finset`, `Data/Finset/Defs.lean:74`). So the `≤`/`⊆` half of
this duplication was *closed* — in 2026 — by making the two spellings syntactically
identical. The `⊔`/`∪` and `⊓`/`∩` half has not been. It is the same wart, half-remediated,
which is strong evidence the split was never mathematically motivated in the first place.

Relatedly, `Order/SetNotation.lean:23-26` describes `Set.sUnion`/`sInter` as "same as
`sSup s` and `sInf s`, but works only for sets of sets", and `iUnion`/`iInter` as "same as
`iSup`/`iInf`, but works only for indexed families of sets". Four redundant definitions
with their own notation (`⋃₀`, `⋂₀`, `⋃`, `⋂`), documented as redundant, kept anyway.

One more prose convention doing structural work — the `Set` docstring
(`Data/Set/Defs.lean:43-46`):

> Although `Set` is defined as `α → Prop`, this is an implementation detail which should
> not be relied on. Instead, `setOf` and membership of a set (`∈`) should be used to
> convert between sets and predicates.

The definitional equality between `Set` and predicate is real, and readers are told in
English not to use it.

### 5.4 `Set` → `Subtype` needs a named coercion, and `attach` exists because of it

- `Set.Elem s := {x // x ∈ s}`, with `instance : CoeSort (Set α) (Type u)`
  (`Data/Set/CoeSort.lean:37,40`). It is marked `@[coe, reducible]`, and the docstring
  explains why: "It is currently an abbreviation so that instance coming from `Subtype`
  are available. If you're interested in making it a `def`, as it probably should be,
  you'll then need to create additional instances (and possibly prove lemmas about them)."
  So the `Set`→`Type` coercion is held together by *reducibility leaking `Subtype`
  instances through*, acknowledged in-source as not what it should be.
- `Finset.coe_sort_coe : ((s : Set α) : Sort _) = s` (`Data/Finset/Defs.lean:178`) — a
  lemma whose entire job is to collapse two different `CoeSort` paths from `Finset` to a
  type.

Because `s : Finset α` is not itself a `Finset ↥s`, every container needs an `attach`:
`Multiset.attach` (`Data/Multiset/Defs.lean:284`), `Finset.attach`
(`Data/Finset/Attach.lean:46`). `attach` is not a mathematical operation; it is the cost of
the Subtype/predicate boundary.

Coercion glue at large: ~3536 `norm_cast` attributes, ~217 lemmas with `toFinset` in the
name, ~61 `coe_*` lemmas in `Data/Finset` alone.

### 5.5 The adjunction is lopsided

`Set.image f s := {f a | a ∈ s}` (`Data/Set/Defs.lean:261`) and
`Set.preimage f s := {x | f x ∈ s}` (`Data/Set/Operations.lean:124`) are the left adjoint
and the functor. The right adjoint exists — `Set.kernImage f s := {y | ∀ ⦃x⦄, f x = y → x ∈ s}`
(`Data/Set/Operations.lean:148`) — and is essentially unused.

Both `Set.mem_image` and `Set.mem_preimage` are `Iff.rfl` (`Data/Set/Operations.lean:136,130`),
so at the `Set` level the asymmetry is not in the proofs — it is in the *shape of the
definition*: preimage is a substitution, image is an existential. The consequences show up
downstream, and at the `Finset` level they become structural (below).

Lemmas by name across all of mathlib:

| notion | lemmas |
|---|---|
| `image` | ~4162 |
| `preimage` | ~1544 |
| `kernImage` | **14** |

The same lopsidedness shows up in the lattice operations, where join beats meet ~3:1 in
the indexed case:

| notion | lemmas |
|---|---|
| `iUnion` | ~1239 |
| `iInter` | ~419 |
| `sUnion` | ~223 |
| `sInter` | ~185 |

In `Data/Set/Image.lean` specifically the two are balanced (61 `image_*` vs 61
`preimage_*`), so the global imbalance comes from downstream use, not from the core file.
**[speculation]** the `iUnion`/`iInter` gap is probably driven by topology and measure
theory, where countable unions appear far more often than intersections — i.e. a genuine
asymmetry of mathematical practice rather than a design flaw. The `kernImage` gap is
different in kind: that one *is* a design gap, since the right adjoint is as canonical as
the left.

At the `Finset` level the adjunction breaks outright: `Finset.preimage` requires an
injectivity side condition and is **noncomputable** —
`noncomputable def preimage (s : Finset β) (f : α → β) (hf : Set.InjOn f (f ⁻¹' ↑s))`
(`Data/Finset/Preimage.lean:31`). So on `Set` the *image* is the hard direction and
preimage is free; on `Finset` it inverts and preimage is the hard one. The difficulty
moves depending on the container, which is a strong sign the container and the operation
are entangled when they should be orthogonal.

### 5.6 Set-builder notation is overloaded across four elaborators

`Data/Set/Defs.lean:98-108` documents that `{x | p x}` elaborates to either a `Set` or a
`Finset` depending on context, with elaborators in four different files "partly overriding"
each other:

- `Data/Set/Defs.lean` — `{x | p x}` as `Set`
- `Data/Finset/Basic.lean` — `{x ∈ s | p x}` as `Finset`
- `Data/Fintype/Basic.lean` — `{x | p x}`, `{x ∉ s | p x}`, `{x ≠ a | p x}` as `Finset`
- `Order/LocallyFinite/Basic.lean` — `{x ≤ a | p x}` etc. as `Finset`

The same surface syntax denotes different types resolved by elaboration order. This is the
purest example in the collections corner of "undetermined choice": the notation does not
name a thing, it names a search.

---

## 6. The shortest version

If the goal is a formalization with nothing ad-hoc, the collections corner says the
obstructions are, in rough order of how much duplication each one generates:

1. **`∈` has no laws.** Every membership fact is restated per container and per subobject
   (~50 `mem_map`s, ~165 `coe_mk`s, a Galois connection proved 25 times). A `Membership`
   class with actual structure — or subobjects derived from a closure operator rather than
   declared one by one — removes most of §5. Worth knowing: mathlib explicitly considered
   the lawful version (`ExtMembership`, `Data/SetLike/Basic.lean:69-73`) and chose against
   it for convenience. This is a decided question, not an unexamined one.
2. **Decidability lives in signatures instead of proofs.** This is the one that costs
   *structure*, not just lines: `Finset` is not a functor (§3.1). Everything that makes
   `Finset` different from `Multiset`-with-`Nodup` traces back here.
3. **Partial functions given junk values instead of total codomains.** `Nat.card`/`ncard`
   returning 0 on infinite input forces a finiteness hypothesis onto nearly every lemma
   and produces theorems that are, in mathlib's own words, "true by coincidence". The
   total version (`encard` into `ℕ∞`) already exists and needs none of it.
4. **Computability encoded as a second copy of the concept rather than as a property of a
   proof.** `Fintype` vs `Finite`, `Set.ncard` vs `Finset.card`, `Finsupp.support` as a
   stored field. In each case the data version exists to keep `#eval` working, and is kept
   apart from the Prop version by a written convention rather than by construction.
5. **One linear container tower where there are two independent axes.** "Remembers order /
   multiplicity / neither" and "is data / is a predicate" are separate; collapsing them
   into `List → Multiset → Finset → Set` is why the same operation is written four times
   under three names.

Underneath all five, a recurring pattern worth naming: **several of these choices are
documented as being made for the elaborator, not for the mathematics** — the junk value
because a dependent `Finite.card` gives "motive is not type correct"; `≤` introduced before
`⊆` "to help the unifier"; `Finset`'s functor instance blocked because "the functor classes
want to run over all types"; `Infinite` as a class so instance search can key on it.
**[speculation]** if that pattern generalizes beyond collections, the interesting question
for the crystal goal may be less "what is the right definition of a finite set" and more
"which parts of mathlib's shape are artifacts of Lean's elaborator rather than of
mathematics" — but that is a hypothesis this study does not test.

## 7. What this study did not cover

- `DFinsupp`, `Array`, `Finmap`/`AList`, `Sym`/`Sym2` beyond counting their `Membership`
  instances.
- Whether the ~4622 `DecidableEq` occurrences are load-bearing or incidental; only the
  collection-defining ones were read.
- The ~326 `Classical.dec*` sites individually, so "essential vs artifact" is unresolved
  for most of them.
- Order/lattice duplication outside `Set`/`Finset` (e.g. `Filter`, which has its own
  `map`/`comap`/`mem_map` copies at `Order/Filter/Map.lean:54`).
