# construction log

Lean 4 (v4.32.1), every file `prelude`, no Init, no deps. Lake project in this directory.

Tags:

- **[built]** in the library, `lake build` checks it
- **[scratch]** checked against the built library in a throwaway file, not in the library
- **[spec]** my reading, not checked by anything

"Kernel-level" here means what `prelude` leaves you: `Sort`, Pi, `inductive`/`structure`,
and `Quot` once `Eq` exists. Anything the Lean *frontend* needed on top is listed in §6 and is
not part of the construction.

File map (dependency order):

| file | step |
|---|---|
| `Math2/Root.lean` | root, ambient instance, `Eq` (free on nothing at Prop, two slots), quotient unlock |
| `Math2/Free.lean` | kind 2 at two slots: `Discrete`, `Path`, `Path₀`, `free`, `free₀` |
| `Math2/Point.lean` | kind 2 at zero and one slots: `Empty`/`False`, `Unit`/`True`, `Sum`/`Or`, `Trunc`/`Lift`, `Sigma`/`Exists`, `Prod`/`And`; the fibred presentation `Arr` |
| `Math2/Op.lean` | kind 1: `op`, `Symm` |
| `Math2/Lawful.lean` | kind 3: `Lawful`, `Cong`, `lawify`, `Skeletal` |
| `Math2/Grid.lean` | kind 4 (self-application) + kind 5: `Fun`, `IsoId`, `grid`, `grid'`, `yoneda`/`coyoneda`, units/counits |
| `Math2/Base.lean` | kind 7: `trunc`, `lift`, `reindex` |
| `Math2/Scale.lean` | kind 4: `Root2` (vertical), `End` and `mon` (horizontal, inverse) |
| `Math2/Compound.lean` | kind 6: `piFam`, `funext`, `prod`, `sum` |
| `Math2/Mirror.lean` | kind 1 continued: path reversal, `free`/`op` and `lawify`/`op` isos, `core`, `symClosure` |
| `Math2/Nat.lean` | shell 2, first step: ℕ |

---

## 1. step 0: the root

```lean
structure Root (Ob : Sort u) where
  Hom : Ob → Ob → Sort v
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
```

**[built]** That is the whole root. Decisions and what they cost:

- **Indexed, not fibred.** "Monoid in spans" (`Hom → Ob × Ob` with unit over the diagonal and
  multiplication over the pullback) needs `Σ`, `Eq`, and a pullback. None exist at step 0.
  The indexed form is a Pi type, which the kernel has. The fibred form is shell 1 (§2.2,
  `Arr`), once the free move has produced `Eq` and `Σ`.
- **One object sort.** `Hom : A → B → V` with `A ≠ B` has no `id`, so "with id + composition"
  forces `A = B`.
- **No laws.** Associativity and unit need an equality between homs. There is no equality at
  step 0. The laws turn up in shell 1 as the fixed locus of a modality (kind 3).
- **The coordinates are universe levels.** `u` (object size) and `v` (the value object `V`).
  `v = 0` is `V = Prop`: the turnstile / relation reading, where laws are automatic. `v > 0`
  is the quiver-with-composition reading. One declaration covers both, so "turnstile = arrow"
  is one term with a level parameter. Both coordinates are ℕ-valued and live in the kernel's
  universe-level arithmetic, outside every type.
- **The ambient instance is free.** `Root.pi : Root (Sort u)` with `Hom A B := A → B`. At
  `u = 0` it is `Root.{1,0} Prop`, entailment between propositions **[scratch]**.
- **Point group of the root: Z/2.** `op` is the only reflection (§2.1). Complement does not
  preserve `id`, so it is not a move on the root; it would act on `Shape` at `v = 0`.

---

## 2. shell 1: each kind applied once to the root

Orbit means: the image under `op`, the image under the `V` coordinate change (Prop vs Type),
whether the result is lawful, and which commuting squares with other moves were checked.

### 2.1 kind 1, reflection: `op`

- `Root.op` swaps the slots and the arguments of `comp`. `op_op` by `Eq.refl`. **[built]**
  Stating the involution needs `Eq`, a kind-2 output: the point group's own law is invisible
  until the free move has run once.
- Mirror condition `Symm`, and `Symm.op`. **[built]**
- Orbit of the *laws* under `op`: `Lawful.op` sends `assoc` to its `symm` and swaps `unit_l`
  with `unit_r`. **[built]**
- **Projections onto the mirror** (needed products and coproducts in `V`; see §3 for why
  that was not a real block):
  - `core R` with `Hom a b := Prod (Hom a b) (Hom b a)`: `core_op` by `Eq.refl`, `core_symm`,
    `core_incl : Fun R.core R`, and `Lawful.core`, whose proof is the laws paired with their
    `op` images (`assoc` with `assoc.symm`, `unit_l` with `unit_r`). Prop twin `core₀` with
    `And`, lawful by `ofProp`. **[built]**
  - `symClosure R := free (Sum (Hom a b) (Hom b a))`: `symClosure_symm` by path reversal with
    a slot swap, `symClosure_unit : Fun R R.symClosure`, lawful by `free_lawful`. Prop twin
    `symClosure₀` with `Or`. **[built]**
- `op` commutes with everything built, either definitionally (`trunc`, `lift`, `reindex`,
  `piFam`, `prod`, `core`, `End`, `mon`, `Root2.co`) or up to an `IsoId` (identity on
  objects, inverse on homs): `free_op` by `Path.reverse` with `reverse_reverse`,
  `lawify_op` by mapping each congruence into the other quotient (`Cong.op_sound`),
  `sum_op` by cases on both objects. **[built]** The pattern: `op` is definitional wherever
  the construction is a limit or a product, and needs a witness wherever it is a colimit or
  a quotient. [spec on the pattern; each instance is built]

### 2.2 kind 2, free ⊣ forget

The kernel's `inductive` is this move. It comes with a *slot count*: the shape it is free on
has two slots (`Ob → Ob → Sort`), one slot (`Ob → Sort`), or zero (a bare `Sort`). Slot
count is a coordinate of the root (the category seed's "slot count"), so all of the
following are one move at three coordinate values, and every one splits into a Prop/Type
twin because the kernel refuses an inductive that may or may not be `Prop` depending on a
level parameter. **[built, all of them]**

| slots | generators | Type twin | Prop twin | what it is |
|---|---|---|---|---|
| 2 | none | `Discrete` | `Eq` | free root on no generators |
| 2 | a shape `H` | `Path H` | `Path₀ H` | free root on a shape |
| 0 | none | `Empty` | `False` | initial object |
| 0 | one point | `Unit` | `True` | terminal object |
| 0 | two types | `Sum` | `Or` | coproduct |
| 0 | one type, across the base | `Lift` (`Sort → Sort`, and `Prop → Sort` at `u = 0`) | `Trunc` (`Sort → Prop`) | value base change, both directions |
| 1 | a family | `Sigma` | `Exists` | total space (fibred presentation at one slot) |
| 1 | a constant family | `Prod` | `And` | product |
| 2 | a root | `Arr` | (`Exists`, twice) | total space of arrows (fibred presentation at two slots) |

- Forget is the projection `Root.Hom : Root Ob → Shape Ob`. Unit `Path.single`, counit
  `free_counit : Fun (free R.Hom) R`. **[built]**
- **Free lands inside the lawful locus**: `free_lawful`, `free₀_lawful`, `eq_lawful`,
  `discrete_lawful`. **[built]**
- **`Eq` is the kernel's `Eq`.** `init_quot` only accepts an environment whose `Eq` has
  exactly this form, and it accepted this one. So the free-on-nothing root at `V = Prop` is
  certified to be the kernel's equality, and it unlocks `Quot`.
- The Type-level free root at two slots **bumps the value level to `max 1 u v`**: a path
  stores its intermediate objects. The Prop twin does not pay this. Same for `Arr`.
- **Twins correspond under truncation**, both directions, for every row: `Trunc.empty`,
  `Trunc.unit`, `Trunc.sum`, `Trunc.sigma`, `Trunc.prod`, `Trunc.lift` and their inverses,
  and `trunc_free`/`free_trunc` for paths. **[built]** That is the `V`-orbit of the whole
  table checked.
- `Trunc ⊣ Lift` as the two transposition maps `Trunc.adj`, `Trunc.adj_inv`. **[built]**
- The fibred presentation: `Arr R` (source, target, hom), `Arr.unit`, and `Arr.compose`
  over the pullback written as `Sigma (fun p : Prod (Arr R) (Arr R) => Eq p.fst.tgt p.snd.src)`.
  **[built]** "Monoid in spans" is therefore shell 1, downstream of `Eq`, `Prod`, `Sigma`.
- Cofree (a right adjoint to forget): not found. **[spec]** it does not exist for
  `Root → Shape`. Recorded as a boundary, not a gap.
- Address note: `Eq` has two readings, free-on-nothing at Prop (here) and the strict
  2-cell that makes laws (kind 4, `Root2` with `two := Root.eq`). Same term, so a commuting
  square.

### 2.3 kind 3, idempotent adjunction (modality)

- Fixed locus `Lawful R`. At `V = Prop` the modality is the identity: `Lawful.ofProp` by
  `Eq.refl`. Reflector `lawify R` (quotient of every hom by `Cong R`), `lawify_lawful`, unit
  `lawify_unit : Fun R R.lawify`, and `lawify_op`. `pi_lawful`, `grid_lawful`, `grid'_lawful`
  by `Eq.refl`. **[built]**
- **Kernel asymmetry between kinds 2 and 3.** Kind 2 is primitive (`inductive`). Kind 3 is
  derived: its reflector needs `Quot`, which needs `Eq`, which is a kind-2 output. Every
  inductive looks "free" syntactically, including the idempotent ones (`Eq`, `Trunc`), so
  "kind = what the monad does" cannot be read off the declaration; it has to be proved.
- **Short, and it stays short.** `Skeletal` (antisymmetry) is stated and `Skeletal.op`
  checked **[built]**, but its reflector must transport a `Sort`-valued family along a
  quotient of *objects*. That is not a free construction of anything; it is an
  identification of types (`propext` at `v = 0`, univalence above). No inductive gives it.
  This is the one branch where "write the inductive" is not the answer. Branch stopped.
- Idempotence and the universal property of `lawify` are statable now (`IsoId` exists) but
  not built. Obligation, not a block.

### 2.4 kind 4, scaling

- **Vertical**: `Root2`, with outer `op` and inner `co`, both involutive, commuting:
  `op_op`, `co_co`, `op_co` by `Eq.refl`. Point group Z/2 × Z/2 at level 2. **[built]**
  Missing: horizontal composition of 2-cells, shell 2.
- **Self-application**: `Fun R S`, `grid Ob : Root (Root Ob)`, and now `grid'`, the root
  over `Sigma (fun Ob => Root Ob)`, objects varying. Both lawful by `Eq.refl`. `Fun.op`.
  **[built]** `Fun` carries no preservation laws; lawful functors are shell 2.
- **Horizontal, inverse direction**: `End R a : Root (Eq a a)`, and `mon R a : Root Unit`
  via `reindex` along `Unit → Eq a a`, with `End_mon`/`mon_End` maps both ways, `mon_op`,
  `Lawful.mon`. **[built]** The monoid cell is the root at the one-point object type; it was
  never a separate cell, only the `Ob` coordinate at `Unit`.
- Internalization (root in `C`) and microcosm: need the fibred form with pullbacks in `C`;
  `Arr.compose` is the case `C = Sort`. Shell 2.

### 2.5 kind 5, dualizing-object witness

- `yoneda R d : Fun R.op Root.pi` and `coyoneda R d : Fun R Root.pi`, `op`-twins. **[built]**
- The witness proper (an equivalence `R ≃ R.op` induced by an object) does not exist on the
  root, as the synthesis said it should not.

### 2.6 kind 6, compound

- `piFam`: dependent product of a family of roots over one `Ob`, `piFam_op` by `Eq.refl`,
  `Lawful.piFam` via `funext` (derived from `Quot.sound`). **[built]**
- `prod R S : Root (Prod Ob Ob')`: `prod_op` by `Eq.refl`, `Lawful.prod` via `Prod.mk_eq`,
  projections `prod_fst`/`prod_snd`. **[built]**
- `sum R S : Root (Sum Ob Ob')`: homs by cases on both objects (`Lift` of a hom when the
  tags agree, `Empty` otherwise), `sum_op` as an `IsoId` (identity on every hom once the
  objects are known), `Lawful.sum` by sixteen-way case split, injections `sum_inl`/`sum_inr`.
  **[built]** The coproduct merges the two hom universes, so it needs the type-level `Lift`;
  the product does not.
- Distributive law / interchange between two compositions only typechecks at one object or
  on a two-sorted shape. Eckmann-Hilton at `mon`, shell 2.

### 2.7 kind 7, change of base

- Value base, both directions now: `trunc` (`Sort v → Prop`, `trunc_op` by proof
  irrelevance, `trunc_lawful`, commutes with free) and `lift` (`Prop → Sort v`, `lift_op`,
  `lift_lawful`). Round trips: `trunc ∘ lift` is the identity on homs (`trunc_lift`, both
  directions); `lift ∘ trunc` has only the unit `lift_trunc_unit : Fun R R.trunc.lift`.
  **[built]** So `trunc ⊣ lift` with `lift` fully faithful: `trunc` is a reflection, which
  is kind 3 again. Kinds 3 and 7 share this address.
- Object base along `f : Ob' → Ob`: `reindex`, `reindex_op`, `Lawful.reindex`,
  `reindex_fun`. **[built]** Middle of `Lan ⊣ res ⊣ Ran`; the adjoints are not built.

---

## 3. the fork that dissolved

Earlier version of this log fenced off six branches as "needing instance-level moves":
mirror projections, the skeletal reflector, binary compounds, coproducts, the reverse value
base change, and a free-standing monoid. Five of the six needed one of `Unit`, `Prod`, `Sum`,
`Sigma`, `Lift`. The objection was: those are the same `inductive` move that produced `Eq`,
so why are they different in kind. Re-examined:

**They are not different in kind.** `Eq` is `inductive` applied to a two-slot shape with no
generators. `Unit` is `inductive` applied to a zero-slot shape with one generator. `Sigma` is
`inductive` applied to a one-slot shape. Slot count is a coordinate of the root, listed as
such by the category seed, and the earlier line was drawn exactly along that coordinate. A
line along a coordinate is not a boundary between kinds. §2.2's table is the whole move at
its three coordinate values, and every entry now carries its twin and its truncation
correspondence, so the orbit is complete where before it was cut.

**The one real difference is elsewhere:** between `inductive` and an *axiom*. The skeletal
reflector needs `Eq (Hom a b) (Hom a' b)` from `Hom a b ≃ Hom a' b`, or `p = q` from
`p ↔ q`. That is an identification of types, and no inductive produces an identification;
inductives produce initial objects. In plain terms: writing `structure Prod` answers "does
the universe have products" the same way writing `inductive Eq` answers "does it have
equality", by exhibiting the free thing; but nothing you can write down exhibits "two
equivalent types are equal", you can only assume it. So §2.3's branch stays stopped, and it
is the only one.

What survives of the earlier observation: the kernel has the right adjoint (Pi) as a
primitive and writes every left adjoint (`Σ`, sums, initial algebras, truncation) with
`inductive`. That is a statement about which half of each adjunction is free, not about
which constructions are allowed.

---

## 4. where the invariant still stands short

| branch | wanted | status |
|---|---|---|
| skeletal reflector | type-level equality transport (`propext` / univalence) | axiom, not a construction; stopped (§3) |
| cofree, `Lan`, `Ran` | right adjoint to forget (spec: does not exist); coends / ends | not built |
| idempotence and universal property of `lawify` | statable via `IsoId` | obligation |
| lawful functors, horizontal 2-cell composition, Eckmann-Hilton at `mon` | shell 2 | not shell 1 |

Everything else listed as short in the first version of this log is now built (§2).

---

## 5. seed hypothesis, scored

- **Root shape `Hom : A → B → V` with one bolt-on.** Held, with `A = B` forced by `id`.
- **ℕ is the one thing the shape cannot make; coordinates are ℕ-valued.** Coordinates: held,
  they are universe levels. ℕ itself: **built at shell 2** (§7). `Nat := (free Loop).Hom unit
  unit` where `Loop` is the one-loop shape on `Unit`: free applied to free-on-one-point. Its
  recursor `Nat.rec'` is derived from `Path.rec` and computes on `zero` and `succ` by
  `Eq.refl`; `add` and its three laws are `free_lawful` instantiated; its `op`-image is
  itself via `Nat.rev`, an involution by `free_op`. So the synthesis' point reads: the
  infinity axiom is the `inductive` command, spent at the free move; ℕ is what the free move
  returns on the smallest nontrivial input.
- **`op` is the single reflection.** Held. Complement fails to preserve `id`.
- **Three real kinds plus base change.** Modality: built, kernel-derived. Dualizing witness:
  representables only, as expected. Compound: `piFam`, `prod`, `sum` all built. Base change:
  `trunc`/`lift`/`reindex` built; `trunc ⊣ lift` makes kinds 3 and 7 overlap.
- **"Kind = what the monad does."** Cannot be read off kernel syntax; proved per case.
- **Add-property is a modality.** Held and built.
- **Kill-shot: unique addresses.** Collisions at shell 1: `Eq` (free-on-nothing / strict
  2-cell), preorder (root at Prop / lawful at Prop), `trunc` (kind 3 / kind 7), every
  Prop/Type twin pair (one move, two declarations by the universe rule), and the mirror
  projections `core`/`symClosure` (kind 1 / kind 3 / kind 2). Each is a *checked* commuting
  square or a checked iso (§2.1 lists which is which). So far "address" behaves as "orbit
  under commuting squares", not as an ill-defined map. Whether that is the kill-shot firing
  or being defused is not something the construction can decide.

---

## 6. frontend artifacts (not kernel facts)

- `unsafe axiom lcErased / lcAny / lcVoid : Type` at the top of `Root.lean`. The code
  generator needs them to exist to emit anything; `unsafe`, so no safe declaration can use
  them.
- `init_quot` only takes effect in a module with **no imports** (`Environment` sets
  `quotInit := !imports.isEmpty`), so `Eq` and `init_quot` sit at the end of `Root.lean`.
  Construction order is unchanged.
- `noncomputable` on every definition that uses a recursor directly or `Quot.lift`. The
  compiler's structural-recursion machinery needs Init's own `PUnit`/`PProd` by name, and its
  `Quot` support needs Prelude internals. Kernel checking is unaffected. The constructions
  here deliberately do not reuse Init's names, so `match` never becomes available.
- `Empty.elim` / `False.elim` are the recursors with the motive filled; the bare recursor of
  a constructor-less inductive takes its motive explicitly.
- `autoImplicit = false` in `lakefile.toml`. `set_option linter.checkUnivs false in` on
  `Root2`.

---

## 7. shell 2, first step built; the rest observed

Built: **ℕ** (`Math2/Nat.lean`, §5). Its orbit is inherited from `free`: lawful, `op`-image
itself via reversal, Prop twin is `True` (via `trunc_free`). Not in the orbit and not
proved: `rev n = n` and commutativity of `add`; both are theorems about ℕ, not symmetries
of the construction.

Observed, not built: horizontal composition on `Root2`; lawful functors (modality on the
grid); `lawify`'s universal property; Eckmann-Hilton at `mon`; every kind applied to every
shell-1 cell.
