# mathlib study — category theory & foundations

Where the asymmetry, ad-hoc structure, and undetermined choices in this corner of mathlib come from.

**Source read:** `langlands/.lake/packages/mathlib` at commit `520045ab14e26149ee970e2e617ca04b09bde5d6` (2026-07-23). 8264 `.lean` files. All paths below are relative to that checkout's `Mathlib/` unless stated.

**Method:** five parallel readers over the actual source; every claim below is tied to a file and a declaration. Anything not read directly is marked **[speculation]**.

---

## 0. the shape of the problem, in numbers

Counts from the checkout (`grep` over `Mathlib/`):

| thing | count |
| --- | --- |
| `structure` declarations | 1711 |
| `class` declarations | 1929 |
| `instance` declarations | 25767 |
| distinct `*Hom` structures | 70 |
| distinct `*Equiv` structures | 32 |
| distinct `*HomClass` classes | 49 |
| distinct `*EquivClass` classes | 13 |
| files mentioning `ULift` | 241 |
| `noncomputable def` | 5825 |
| `noncomputable section` | 1362 |
| bare `classical` tactic calls | 2705 |
| `open scoped Classical` | 679 |
| `Category.{` written by hand | 2745 |

Import direction, which sets the whole frame: **0** files under `CategoryTheory/` import anything from `Algebra/`, and **0** files under `Algebra/` outside `Algebra/Category/` import anything from `CategoryTheory/`. 1509 of 8264 files touch `CategoryTheory` at all. The two hierarchies are siblings, not parent and child — and the glue between them is a dedicated subtree: ~260 files across `Algebra/Category/` (149), `Topology/Category/` (61), `CategoryTheory/Category/` (24), `Order/Category/` (19), plus small ones under `MeasureTheory/`, `Probability/`, `Topology/Algebra/`, `Topology/Order/`.

The recurring shape, stated once and then evidenced throughout:

> mathlib defines the **concrete** thing first, defines the **general** thing later, proves an `≃` / `≃o` / `≌` between them, and then **keeps both** — because the concrete one is load-bearing for thousands of downstream `rfl`s.

This is not ignorance of the unification. The bridges are all there and all proved. It's that in a defeq-sensitive system, replacing a concrete definition by an instance of a general one is only free when the two are *definitionally* equal, and mathlib repeatedly pays real cost trying to force that (`delta%`, `implicit_reducible`, `Quotient.mk''`, `set_option backward.isDefEq.respectTransparency false`, diamond regression tests) rather than settle for a mere equivalence. **[speculation — this framing is a read of the pattern, not something the source states.]**

---

## 1. the concrete-hierarchy ↔ CategoryTheory seam

### 1.1 `ConcreteCategory` is no longer "a faithful functor to Set"

The refactor here is done and went further than tidying. `HasForget` as a standalone class **no longer exists** — only `HasForget₂` survives (`CategoryTheory/ConcreteCategory/Forget.lean:88`). `forget C` is now an `abbrev` built *from* the `ConcreteCategory` instance (`Forget.lean:48`), so the faithful-functor-to-Type that used to be the definition of concreteness is now derived.

What replaced it (`CategoryTheory/ConcreteCategory/Basic.lean:61`):

```lean
class ConcreteCategory (C : Type u) [Category.{v} C]
    (FC : outParam <| C → C → Type*) {CC : outParam <| C → Type w}
    [outParam <| ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] where
  hom : ∀ {X Y}, (X ⟶ Y) → FC X Y
  ofHom : ∀ {X Y}, FC X Y → (X ⟶ Y)
  ...
```

The categorical notion of "concrete" is one line. What's here instead is a bijection between the category's hom type and a **separately chosen, externally supplied** bundled-hom type `FC`, plus four coherence equations. The design is an admission that the categorical hom type and the algebraist's hom type are two different things that must be glued, rather than one being *defined as* the other.

Consequences in the same file:

- `ToType` and `ToHom` (`Basic.lean:84,91`) are `abbrev`s with `@[nolint unusedArguments]`, commented "Need the instance to trigger unification that finds `CC`" and "This is an `abbrev` so that instances on `X` (e.g. `Ring`) do not need to be redeclared". The object→type map is deliberately elaboration-transparent so instances leak through. That's a workaround for the carrier not literally *being* the type.
- The implementation note at `Basic.lean:24-27` refuses `CoeSort` for object→type, because `[ConcreteCategory C]` and a concrete `C` would elaborate to different coercions. A defeq asymmetry baked into the design.
- `ConcreteCategory.instFunLike` — "a morphism in a concrete category is a function-like thing" — is **deprecated, "No replacement"** (`Basic.lean:104`), downgraded to a bare `CoeFun` (`Basic.lean:100`). So hom types of concrete categories are *not* in the FunLike hierarchy; the bundled homs they wrap are. Two coercion mechanisms for one arrow, and the cheaper one won.

Residue: `Topology/Category/TopCat/Basic.lean:168-177` still carries deprecated `TopCat.coe_of_of`, whose *statement* spells out `@DFunLike.coe` twice with full explicit instance arguments — one of them the deprecated instance — to say that two definitionally equal coercions are equal. A lemma that exists only because there were two paths to "apply this arrow to this point".

### 1.2 `Bundled` is dead where it was general, alive where it's accidental

`CategoryTheory/ConcreteCategory/BundledHom.lean` and `UnbundledHom.lean` are **literally empty** — a header plus `deprecated_module (since := "2026-02-02")`. The generic machinery that derived `Category` + concreteness from "a class with a hom-type and a composition" is gone.

`Bundled.lean` still contains the `Bundled` structure, and its own docstring (22-24) says it "will be deprecated in the future in favor of defining the category manually". The inversion: the *general* device got removed and every category now writes the *specific* version by hand.

`Bundled` isn't unused, though — it survives serving the categories that are **not** concrete: `CategoryTheory/Category/Quiv.lean:28` (`Quiv := Bundled Quiver`) and `CategoryTheory/Groupoid/Grpd/Basic.lean:39` (`Grpd := Bundled Groupoid`), the latter with a comment at line 23 saying outright "Though `Grpd` is not a concrete category, we use `Bundled`". A file under `ConcreteCategory/` surviving only to serve non-concrete categories is pure historical accident.

### 1.3 what "define the category manually" costs

Every one of `MonCat`, `CommMonCat`, `MagmaCat`, `Semigrp`, `GrpCat`, `CommGrpCat`, `SemiRingCat`, `RingCat`, `CommSemiRingCat`, `CommRingCat`, `ModuleCat`, `TopCat` is a hand-rolled `structure ... where carrier : Type u [str : <class> carrier]` (`Algebra/Category/Grp/Basic.lean:39`, `ModuleCat/Basic.lean:57`, `Topology/Category/TopCat/Basic.lean:31`) **plus its own one-field `Hom` wrapper** (`MonCat/Basic.lean:79`, `Grp/Basic.lean:73`, `Ring/Basic.lean:70,236,584`, `ModuleCat/Basic.lean:93`, `TopCat/Basic.lean:72`):

```lean
structure Hom (M N : ModuleCat.{v} R) where
  private mk ::
  hom' : M →ₗ[R] N
```

So the stack is: raw function → `LinearMap` bundle → `ModuleCat.Hom` wrapper. The third layer has **no mathematical content**; it exists purely so the category's hom type isn't defeq to the bundled-hom type, so unification doesn't unfold across the seam.

Each category then repeats ~15-20 declarations under the same names: `CoeSort`, `attribute [coe]`, `of`, `Category`, `ConcreteCategory`, `Hom.hom`/`ofHom` abbrevs, `Hom.Simps.hom` + `initialize_simps_projections`, then `coe_id`, `coe_comp`, `ext`, `coe_of`, `hom_id`, `id_apply`, `hom_comp`, `comp_apply`, `hom_ext`, `hom_ofHom`, `ofHom_hom`, `ofHom_id`, `ofHom_comp`, `ofHom_apply`, `inv_hom_apply`, `hom_inv_apply`, `Inhabited`.

And mathlib knows: `Algebra/Category/MonCat/Basic.lean:116-118` and the identical comment at `TopCat/Basic.lean:102` read "The results below duplicate the `ConcreteCategory` simp lemmas, but we can keep them for `dsimp`." The general lemmas exist *and* the specific copies exist, kept for definitional-unfolding reasons. Cleanest single instance of "the general notion exists and the concrete one was built anyway".

There's an unprincipled split inside the boilerplate too: the Grp/Mon/Semigrp family defines `of` as a separate `abbrev` (`MonCat/Basic.lean:62`, `Grp/Basic.lean:59`), while the Ring family names the constructor `of` directly (`structure RingCat where of :: carrier`, `Ring/Basic.lean:197`) and then needs an `@[app_delab]` delaborator hack (`Ring/Basic.lean:43-48`, repeated verbatim four times) to stop `of R` printing as a record literal. Two solutions to one cosmetic problem in adjacent files. **[speculation:** no comment explains the split, so "unprincipled rather than deliberate" is inference.**]**

`to_additive` covers the Mon/Grp/Semigrp family but not the meta commands: `MonCat/Basic.lean:113-114` writes `initialize_simps_projections Hom (hom' → hom)` and then `initialize_simps_projections AddMonCat.Hom (hom' → hom)` again by hand. The Ring family gets no `to_additive` help at all — the four structures in `Ring/Basic.lean` are near-identical ~180-line clones.

Forgetful functors are hand-written per pair with their own `fullyFaithfulForget₂To...` and `Full` instance: `CommMonCat → MonCat` (`MonCat/Basic.lean:378`), `CommGrpCat → GrpCat` / `→ CommMonCat` (`Grp/Basic.lean:407,432`), `RingCat → SemiRingCat` / `→ AddCommGrpCat` (`Ring/Basic.lean:334,350`), `ModuleCat → AddCommGrpCat` (`ModuleCat/Basic.lean:227`). `HasForget₂.trans` exists (`Forget.lean:136`) but is a `@[reducible] def`, not an instance — composition of forgetful functors is not automatic.

### 1.4 Group-as-structure vs Group-as-one-object-category

The one-object-category view is **already formalized and proven equivalent**, then ignored. `CategoryTheory/SingleObj.lean`:

- `SingleObj M` gets its category structure from `Monoid M` (line 60/68), groupoid from `Group G` (84)
- `SingleObj.mapHom : (M →* N) ≃ SingleObj M ⥤ SingleObj N` (112) — monoid homs *are* functors, proven
- `SingleObj.toEnd : M ≃* End (star M)` (101) closes the loop
- `SingleObj.toCat : MonCat ⥤ Cat` (240) with `toCat_full` / `toCat_faithful` — the bridge is fully faithful

`MonCat` is then built from scratch with no reference to any of it.

Two details: `SingleObj.categoryStruct` has `comp x y := y * x` (62) — composition is *reversed* multiplication, with `comp_as_mul` (76) recording the flip. An arbitrary orientation carried forever.

There are in fact **three monoids** in mathlib:

1. `Monoid M`, a class on a type (`Algebra/Group/Defs.lean:673`)
2. `SingleObj M`, a category
3. `MonObj X` / `AddMonObj X`, a monoid object in a monoidal category (`CategoryTheory/Monoidal/Mon.lean`), with `GrpObj`/`AddGrpObj` on top (`Monoidal/Grp.lean:41`)

(3) is bridged back to the bundled categories **by hand, per case, noncomputably**: `monTypeEquivalenceMon : Mon (Type u) ≌ MonCat.{u}` (`Monoidal/Internal/Types/Basic.lean:78`), `grpTypeEquivalenceGrp` (`Types/Grp.lean:58`), `commGrpTypeEquivalenceCommGrp` (`Types/CommGrp_.lean:69`) — each in its own file, each needing a *further* natural iso for compatibility with `forget₂` (`Types/Grp.lean:69`, `Types/CommGrp_.lean:80,88`). Four objects, four hand-built equivalences, four compatibility squares. The `GrpObj` docstring (`Monoidal/Grp.lean:40`) says it plainly: "A group object internal to a cartesian monoidal category. **Also see the bundled `Grp`.**"

The TODO list at `Monoidal/Mon.lean:32-41` is a list of things that should be theorems and aren't: `Mon MonCat ≌ CommMonCat`, `Mon TopCat ≌ [bundled topological monoids]`, `Mon AddCommGrpCat ≌ RingCat`. Each is a place where the general construction would *produce* a structure mathlib instead defined by hand.

### 1.5 the additive/multiplicative split is provably vacuous

`Algebra/Category/Grp/EquivalenceGroupAddGroup.lean:72` proves `groupAddGroupEquivalence : GrpCat ≌ AddGrpCat`, implemented as `obj X := AddGrpCat.of (Additive X)`, `map f := AddGrpCat.ofHom f.hom.toAdditive` (30-33); line 81 does the same for `CommGrpCat ≌ AddCommGrpCat`. The entire multiplicative/additive split — the thing `to_additive` exists to manage, the thing that doubles the class hierarchy — is a type-synonym relabeling, and mathlib has the theorem saying so.

Similarly `Algebra/Category/Grp/ZModuleEquivalence.lean:48` proves `forget₂ (ModuleCat ℤ) AddCommGrpCat` is an equivalence: abelian groups and ℤ-modules, formalized twice.

### 1.6 data that could be derived, in the algebra classes

`Algebra/Group/Defs.lean` has the canonical primitive-choice-as-data examples:

- `class NPow` (~649), commented "`NPow` is an implementation detail of `Monoid`. It is needed because it is impossible to extend `Pow M ℕ` and `Pow M ℤ` at the same time." A class existing to route around an elaborator limitation.
- `Monoid extends Semigroup, MulOneClass, NPow` with `npow := npowRecAuto` and proof fields `npow_zero`/`npow_succ` (~673-679). `npow` is derivable (`npowRec` is right there) but carried as overridable data so instances can dodge defeq diamonds.
- `DivInvMonoid` (996): `div := DivInvMonoid.div'`, `div_eq_mul_inv` by `rfl`, `zpow := zpowRec npowRec`, plus three `zpow_*` proof fields. Division is *defined* as `a * b⁻¹` and still a field.
- `SubNegMonoid.sub'` (1016) exists as a named definition solely so the `Sub` field "will not be unfolded at `.instance` transparency". Definitional transparency managed by hand.
- `Group extends DivInvMonoid` with one axiom `inv_mul_cancel` (1219), `AddGroup` the same (1230), wired together after the fact by `attribute [to_additive] Group` (1233).

Net: `Monoid` carries 2 ops + 1 derived-but-overridable op; `DivInvMonoid` 2 more. Roughly half the *data* in the group hierarchy is provably determined by the rest and stored anyway, for defeq control.

### 1.7 the hom bundles

Atoms are uniform: `ZeroHom`, `OneHom`, `AddHom`, `MulHom` (`Algebra/Group/Hom/Defs.lean:85,114,169-181,294-298`) are each `{toFun, map_X'}` with no `extends`. `MonoidHom extends OneHom M N, M →ₙ* N` (~366) is clean; `NonUnitalRingHom extends α →ₙ* β, α →+ β` (`Algebra/Ring/Hom/Defs.lean:61`) keeps it.

It breaks once, deliberately: `RingHom extends α →* β, α →+ β, α →ₙ+* β, α →*₀ β` (`Ring/Hom/Defs.lean:296`) — four parents, two of them transitively containing the other two, and the docstring admits it's "in order to put the fields in a sensible order". Structural redundancy chosen for field ordering.

The `*Class` layer mirrors the `extends` graph mechanically along **tree** edges (`MonoidHomClass extends MulHomClass, OneHomClass`, ~378; `RingHomClass extends MonoidHomClass, AddMonoidHomClass, MonoidWithZeroHomClass`, `Ring/Hom/Defs.lean:326`) — but every **non-tree** edge needs a hand-written bridge: `RingHomClass.toNonUnitalRingHomClass` (`Ring/Hom/Defs.lean:345`), `AlgHomClass.linearMapClass` (`Algebra/Algebra/Hom.lean:61`), both `(priority := 100)`. Mechanical on a tree, manual on a DAG.

Per bundle there are **two** hand-written instances, `FunLike` and `*Class`, never derived — `OneHom.funLike`/`oneHomClass` (192-198), `RingHom.instFunLike`/`instRingHomClass` (361-374), `LinearMap.instFunLike`/`semilinearMapClass` (`Algebra/Module/LinearMap/Defs.lean:197-208`), `AlgHom.funLike`/`algHomClass` (`Algebra/Hom.lean:85-97`), `ContinuousMap.instFunLike`/`instContinuousMapClass` (`Topology/ContinuousMap/Defs.lean:77-82`), `OrderHom` (`Order/Hom/Basic.lean:224-229`) — each with the same `cases f; cases g; congr` proof.

The `id`/`comp`/`comp_id`/`id_comp`/`comp_assoc`/`cancel_left`/`cancel_right` API is re-proved per bundle (`Group/Hom/Defs.lean:736-897`, `Ring/Hom/Defs.lean:173-287`, `LinearMap/Defs.lean:266-556`, `Algebra/Hom.lean:224-269`). **Every hom family re-proves that it forms a category, without ever saying "category".** `Group/Hom/Defs.lean:513-516` labels its own block "completely uninteresting lemmas about coercion to function, that all homs need".

Two families escape in opposite directions:

- **`LinearMap`** carries a ring hom `σ` as a type-level parameter (`LinearMap/Defs.lean:85`), so `SemilinearMapClass` has *three* `outParam`s where every other `*Class` has two (108), `LinearMapClass` is an `abbrev` instantiating σ to `RingHom.id` (122), composition needs `[RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]` (486) and inversion `[RingHomInvPair]` (561). Whether `g ∘ f` even *typechecks* is a typeclass problem. Meanwhile `RingHom.toSemilinearMap` (471) shows ring homs are a degenerate semilinear map — the generalization exists and the specialization stays primitive.
- **`OrderHom`** goes the other way: `OrderHomClass` is not a bespoke class but `abbrev OrderHomClass F α β := RelHomClass F (≤) (≤)` (`Order/Hom/Basic.lean:122`), and `OrderIso`/`OrderEmbedding` are `abbrev`s for `RelIso`/`RelEmbedding` (93-94, 105-106). One generic "preserves a relation" notion, specialized by argument.

That second one is exactly the crystal-pure move the algebraic hierarchy declines to make: **there is no generic "preserves this operation" class that `OneHomClass` and `MulHomClass` instantiate** — they're written out separately and `to_additive` doubles them.

### 1.8 FunLike itself

`Data/FunLike/Basic.lean` is unusually honest. The header (112-122) states the payoff as "defining `CoolerHomClass` only takes a constant amount of effort, instead of linearly increasing the work per `MyHom`-related declaration", and the design-rationale section (124-131) records that `FunLike` was made **unbundled** — children take `[FunLike F A B]` rather than extending — because "it's easy to verify a type does **not** have a `FunLike` instance by checking the discrimination tree once instead of searching the entire `extends` hierarchy". The shape of the central abstraction is set by instance-search performance, not mathematics.

The `outParam`s on `α β` likewise (79-82): "This is required to see through type synonyms, which is important in the category theory library. Also, it appears having them as `outParam` is slightly faster." Type synonyms — i.e. `Additive`/`Multiplicative`/`Opposite`, all consequences of the duplication above — have bent the signature of the base class.

Inconsistencies read directly:

- `DFunLike.coe_injective'` was renamed to `coe_injective` (deprecated alias, `FunLike/Basic.lean:169`, since 2026-06-04), but `EquivLike` (`Data/FunLike/Equiv.lean:150`) still has a field literally named `coe_injective'`. Half-finished rename.
- `EquivLike` doesn't extend `FunLike`; it has its own `coe` *and* `inv`, producing `EquivLike.toFunLike` at priority 100 (`Equiv.lean:161`) plus `toEmbeddingLike` (172). Three overlapping coercion classes with hand-set priorities.
- `Data/FunLike/IsApply.lean` is a **new third layer** (2026) adding fifteen classes — `IsZeroApply`, `IsOneApply`, `IsOneApplyEqSelf`, `IsAddApply`, `IsMulApply`, `IsMulApplyEqComp`, `IsSubApply`, `IsDivApply`, `IsNegApply`, `IsInvApply`, `IsVAddApply`, `IsSMulApply`, `IsPowApply`, `IsNatCastApply`, `IsIntCastApply` — whose entire content is "the pointwise operation is the pointwise operation". The file itself says "there should be generally an `IsAddApply` instance with the proof usually being `rfl`". A universally-expected, almost-always-`rfl` fact promoted to fifteen typeclasses.

### 1.9 one-line summary of the seam

Three separate copies of every morphism concept — the bundled struct (`MonoidHom`), the property class (`MonoidHomClass`), the categorical wrapper (`MonCat.Hom`) — none defined in terms of the others, all three needing hand-written instances per case, all three sitting on a `FunLike` whose shape was chosen for discrimination-tree performance. The bridges proving they're all the same thing (`SingleObj.mapHom`, `monTypeEquivalenceMon`, `groupAddGroupEquivalence`, `forget₂ (ModuleCat ℤ) AddCommGrpCat`) all exist, are all proven, and are all **downstream** of the definitions rather than upstream — so nothing is ever *derived* through them.

---

## 2. duality and `Opposite`

### 2.1 there are four duality mechanisms, and none is defined in terms of another

Mathlib does not have *a* notion of dual. It has four, built at four different times on four different technical foundations:

| | what it is | double-dual defeq to `α`? |
| --- | --- | --- |
| `Opposite α` (`Data/Opposite.lean:33`) | a one-field `structure` | **no** |
| `MulOpposite` / `AddOpposite` (`Algebra/Opposites.lean:65`) | `def MulOpposite α := PreOpposite α`, `PreOpposite` (56) being the actual structure | **no** |
| `OrderDual α` (`Order/OrderDual.lean:36`) | `def OrderDual (α : Type*) : Type _ := α` — a bare synonym | **yes** |
| `@[to_dual]` (`Tactic/Translate/ToDual.lean`, `Tactic/ToDual.lean`) | a metaprogram; **no type-level dual at all** | n/a |

Plus a fifth analogue sitting right beside #2: `Additive` / `Multiplicative` (`Algebra/Group/TypeTags/Basic.lean:42,46`) are bare-def synonyms. So even *within* `Algebra/`, two structurally identical jobs — a type tag that reinterprets a structure — got opposite implementations, one a synonym and one a wrapper.

The implementation notes on #1-#3 disagree with each other. `Algebra/Opposites.lean` (~30-55): in mathlib3 `αᵐᵒᵖ` was a synonym marked irreducible after the API was built; mathlib4 uses a structure "because it is not possible to change the reducibility of a declaration after its definition, and because Lean 4 has definitional eta reduction for structures", and `PreOpposite` is described as "a compromise" between making `MulOpposite α = AddOpposite α = α` and having no defeqs among those three types. `Data/Opposite.lean:68` makes the irreducibility *deliberate*: `op_inj_iff` is proved via injectivity rather than `Iff.rfl` specifically so `dsimp` can't see through it. `Order/OrderDual.lean` (~21-26) keeps the bare synonym and issues a warning instead: "One should not abuse definitional equality between `α` and `αᵒᵈ`. Instead, explicit coercions should be inserted: `OrderDual.toDual` / `OrderDual.ofDual`." Same problem, opposite answers — and the order version enforces by *convention* what the algebra version enforces by *type*.

The cost difference shows in the instance bodies. `OrderDual`: `instance [h : Nonempty α] : Nonempty αᵒᵈ := h` — the instance *is* the original, and `toDual`/`ofDual` (127, 131) are literally `Equiv.refl _`, so every transport lemma is `rfl` (`toDual_le_toDual ... := .rfl`, 150). `MulOpposite`: `instance instMul [Mul α] : Mul αᵐᵒᵖ where mul x y := op (unop y * unop x)`, with proofs running through `unop_injective <| ...` — real `op`/`unop` simp traffic every time.

**No bridges between them.** `Data/Opposite.lean` and `CategoryTheory/Opposites.lean` never mention `MulOpposite`; `Algebra/Opposites.lean` never mentions `OrderDual`. The one bridge that exists is `CategoryTheory.orderDualEquivalence : Xᵒᵈ ≌ Xᵒᵖ` (`CategoryTheory/Category/Preorder.lean:140`), and it's on the nose (`unitIso := Iso.refl _`, `counitIso := Iso.refl _`) — used **exactly three times in all of Mathlib** (`ComposableArrows/Basic.lean:982`, `Subobject/ArtinianObject.lean:96,100`). And the `MulOpposite`↔`Opposite` bridge that ought to exist doesn't: `CategoryTheory/Endomorphism.lean:88` has `mulActionLeft : MulAction (End X)ᵐᵒᵖ (X ⟶ Y)`, but `End (op X) ≃* (End X)ᵐᵒᵖ` is nowhere stated in the library.

(Note for anyone with older notes: `Order/Synonym.lean` is now a 16-line `deprecated_module` stub.)

### 2.2 the categorical opposite is not an involution on the nose

Because `Opposite` is a structure, `(Cᵒᵖ)ᵒᵖ` is not `C`. Mathlib therefore has to build the double-dual as an *equivalence of categories*: `unopUnop : Cᵒᵖᵒᵖ ⥤ C` (`CategoryTheory/Opposites.lean:139`), `opOp : C ⥤ Cᵒᵖᵒᵖ` (145), `opOpEquivalence : Cᵒᵖᵒᵖ ≌ C` (152), plus `IsEquivalence` instances for both directions (158, 161).

The file opens by admitting it (22-23): "because we do not have a definitional equality `op (op X) = X`, there are quite a few variations that are needed in practice."

This is the single most consequential choice in the area. If `op` were an involution definitionally, "the dual of the dual statement is the original statement" would be `rfl` and every dual theorem would follow by a syntactic transformation. Instead every dualisation is a transport along an equivalence, written out by hand.

Measured friction: **293** `unop_op`/`op_unop` rewrites across 108 files, clustering hardest in `CategoryTheory/Limits` (58); **387** uses of `Quiver.Hom.op_inj`/`unop_inj` as pure proof glue; **126** call sites routing through the double-dual functors.

The residue in `Opposites.lean` itself is a wall of coherence lemmas: `Quiver.Hom.op_inj`, `unop_inj`, `unop_op`, `unop_op'`, `op_unop`, `unop_mk` (40-62); `unop_id`, `op_id_unop`, `op_comp`, `op_id`, `unop_comp`, `unop_id_op`, `op_comp_unop` (79-104); `op_comp_assoc`/`unop_comp_assoc` (124, 129), commented "these need to be proven manually as the original lemmas are only stated in terms of `CategoryStruct`s". Then the same shape one level up for functors: `opUnopIso`, `unopOpIso`, `opHom`, `opInv`, `opComp`, `unopComp` (224-266) — where `opComp`/`unopComp` are `Iso.refl _`, i.e. the content is trivial and the *statement* still has to exist so `simp` can move across it. `Quiver.Hom.unop_op'` (54) even carries a `no_index` annotation. None of these would exist if the opposite were a synonym.

The wrapper also defeats unification outright: `Yoneda.lean` needs two `unif_hint`s (92, 98) just to make `(coyoneda.obj (op X)).obj Y` unify with `X ⟶ Y`.

Contrast the order side, where `OrderDual α := α` makes `αᵒᵈᵒᵈ = α` free and the whole class of coherence lemmas doesn't arise. The `≤` instance is a one-liner (`Order/OrderDual.lean:~48`: `⟨fun a b ↦ h.le b a⟩`), and `Preorder`, `PartialOrder`, `LinearOrder`, `DecidableLE`, `DecidableLT` fall out in two or three lines each (~71-90).

### 2.3 duality IS automated for orders, barely for categories

`Tactic/ToDual.lean` (56 lines, 2025, Jovan Gerbscheid) plus `Tactic/Translate/ToDual.lean` is a genuine translation framework built on the same `Translate` core as `to_additive`: it maps `LE.le`/`LT.lt`/`GE.ge`/`GT.gt` to each other with argument reordering (`attribute [to_dual self (reorder := 3 4)]`), inserts casts for `DecidableLE`/`DecidableLT`, and even tags the `Lean.Grind.Order` lemmas "in order to translate `grind` proofs". It is a *name-and-term rewriter* — there is no type-level dual involved at all.

Adoption, counted:

- `@[to_dual` in `Order/`: **2703**
- `@[to_dual` in `CategoryTheory/`: **466**, across only **24 of 1089 files**
- `to_additive` library-wide, for comparison: **16273**

So order duality is largely mechanised and categorical duality has a toehold. In `Order/Lattice.lean` there are 115 `to_dual` tags against 7 mentions of `αᵒᵈ` — `SemilatticeInf` itself is `@[to_dual]` (80), and `le_sup_left` / `sup_le` / `sup_le_iff` all generate their Inf twins. The old `:= @foo αᵒᵈ _ _` idiom is essentially extinct in `Order/` (two hits library-wide: `Order/Atoms.lean:751`, `Order/Lattice.lean:539`), though the `(α := αᵒᵈ)` spelling survives in unmigrated files (159 in `Order/`, 463 total).

In CategoryTheory, where it has reached, it's clean: `Limits/Cones.lean` has 93 `to_dual` uses against 72 declarations (`Cocone.extend`, `extendId`, `extendComp`, `postcompose`→`precompose`, `whiskering`, `forget`, `functoriality` all generated); `Limits/IsLimit.lean` has 60; `EpiMono.lean` has 27, generating `unop_mono_of_epi` / `op_mono_of_epi` from the epi versions (27-32); `Adjunction/Basic.lean:122` declares `to_dual_name_hint Left Right` and puts `IsLeftAdjoint`/`IsRightAdjoint` (136, 141) on the generator. But `Mono` and `Epi` themselves are still two independently declared classes with dual field names `left_cancellation`/`right_cancellation` (`CategoryTheory/Category/Basic.lean:321,328`) — neither is *defined* as the other's opposite.

The one place duality is built into a definition rather than applied after it: `Limits/Shapes/Biproducts.lean`, where `Bicone`/`IsBilimit` carry both sides structurally, paying off in `HasBiproductsOfShape.colimIsoLim`.

### 2.4 where `to_dual` gives up

**221 declarations are tagged `to_dual none`** — explicitly marked as having no dual. Heaviest: `Order/Interval` (23), `CategoryTheory/Adjunction` (20), `CategoryTheory/Comma` (18), `Topology/Order` (15). Another **221** are `to_dual existing`, i.e. the automatic name didn't match and a human linked the pair by hand; **528** are `to_dual self`.

Two documented structural limits:

- **A constant can't have more than one dual** (`Tactic/ToDual.lean:23-27`). So `Monotone f` is registered *self*-dual (both sides flip) and can never reach `Antitone f` (only the codomain flips) — `Order/Monotone/Defs.lean:65,71` gives each its own `to_dual_insert_cast`. The Monotone↔Antitone duality is therefore permanently hand-maintained.
- **It doesn't know that `Type _`'s category shouldn't be dualised**: two literal TODOs at `Limits/IsLimit.lean:513,567`. That's why the whole Yoneda-flavoured tail of that file (663-788: `IsColimit.homIso_hom`, `natIso`, `homIso'`, `isoUniqueCoconeMorphism`, `coconeOfHom`, `homOfCocone`, `colimitCocone`, `ofCorepresentableBy`, `corepresentableBy`) is hand-mirrored against 571-660.

### 2.5 limits and colimits: written out twice, bridged afterwards

The clearest case in the library, and the dual isn't missing — it's doubled.

`Limits/IsLimit.lean` declares `IsLimit` (55) and `IsColimit` (68) as two primitive structures in one file, each with its own ~350 lines of API. `Limits/Cones.lean` (904 lines) declares `Cone` (118) and `Cocone` (135), then `ConeMorphism` (230) and `CoconeMorphism` (239).

`Limits/HasLimits.lean` is 1308 lines split down the middle: the limit API runs to 638, then `section Colimit` (639-1211) re-declares `ColimitCocone` (640), `HasColimit` (647), `HasColimitsOfShape` (661), `HasColimitsOfSize` (672), `HasColimits` (679) — same field layout, reworded docstrings, **no `op` anywhere in the definitions**. The file's imports (8-10) are `Limits.IsLimit`, `EssentiallySmall`, `Functor.EpiMono`; `Opposites` is not among them, so the op trick is not even in scope where the duplication happens.

The op-transport then sits at the *end of that same file* (`section Opposite`, 1217-1304): `IsLimit.op`, `IsColimit.op`, `IsLimit.unop`, `IsColimit.unop`, `isLimitOfOp`, `isColimitOfOp`, `isLimitOfUnop`, `isColimitOfUnop`, `isLimitEquivIsColimitOp`, `isColimitEquivIsLimitOp` — and `IsLimit.op` and `IsColimit.op` have **identical eleven-line tactic proofs typed out twice**. The op trick exists to move between `C` and `Cᵒᵖ`, not to save labour.

`Limits/Opposites.lean` (616 lines, 96 declarations, **zero `to_dual`**) is the same thing again at file scale: `isLimitConeLeftOpOfCocone`/`isColimitCoconeLeftOpOfCone` ×4 for leftOp/rightOp/unop/op, `hasLimit_of_hasColimit_*` ×4 and `hasColimit_of_hasLimit_*` ×4, then the `limitOpIsoOpColimit`/`colimitOpIsoOpLimit` families with their `_hom_comp_π`/`_inv_comp_ι` lemmas — all typed twice. The old mechanism sitting untouched right next to `Cones.lean`'s new one, in the same directory.

Scar tissue: `set_option backward.isDefEq.respectTransparency false in` immediately before the first bridge definition (~35). That option appears **5591 times across 1539 files** library-wide.

### 2.6 missing and asymmetric duals

**One-sided in CategoryTheory:**

- `Subobject` exists (`Subobject/Basic.lean:102`); there is no quotient-object notion. `WellPowered` (`Subobject/WellPowered.lean:48`) has no `WellCopowered`.
- `Sheaf` exists; `cosheaf` returns **zero hits** library-wide, as does "cotopology".
- `Shapes/Images.lean` (94 decls) defines `ImageFactorisation`, `HasImage`, `HasImages`, `ImageMap`, `HasImageMap`, `HasImageMaps`, `StrongEpiMonoFactorisation` — **no `HasCoimage` at all**. Coimage appears only downstream in `Abelian/Images.lean`.
- `Limits/MonoCoprod.lean` and `Shapes/DisjointCoproduct.lean` are coproduct-only; `MonoProd`/`DisjointProduct` return 0 hits.
- `InitialMonoClass` (`Shapes/IsTerminal.lean`) has no dual class, dragging `IsInitial.mono_from` and `InitialMonoClass.of_isInitial`/`of_isTerminal`/`of_initial`/`of_terminal` with it.
- `Shapes/Opposites/` covers only 5 shapes (Equalizers, Filtered, Kernels, Products, Pullbacks).
- Pullback is a **17-file directory** (`Assoc`, `Pasting`, `Square`, `CommSq`, `Cospan`, `Equifibered`, `EquifiberedLimits`, `Mono`, `ChosenPullback`, `IsPullback/`…) with **no Pushout directory**. Pushouts live as guests inside pullback-named files, and `Equifibered.lean`, `EquifiberedLimits.lean`, `ChosenPullback.lean`, `CommSq.lean` have zero pushout content.
- `Projective/Internal.lean` has no injective counterpart.

**Injective vs Projective is the sharpest case.** `Preadditive/Injective/Basic.lean:176` states `injective_iff_projective_op : Injective J ↔ Projective (op J)` and 179 the converse. That bridge is used **exactly once in all of Mathlib** — at line 184, three lines later. Everything else is rebuilt by hand: `Injective/Basic.lean` is 374 lines against `Projective/Basic.lean`'s 278, and neither file has a single `to_dual` tag.

**One-sided in Order:**

- `ConditionallyCompleteLinearOrderBot` (`Order/ConditionallyCompleteLattice/Defs.lean:92`) has no `...Top` — 0 hits library-wide. It adds `csSup_empty : sSup ∅ = ⊥`, an ℕ-shaped convention with no dual.
- `WellFoundedLT.toOrderBot` (`Order/WellFounded.lean:379`) and `WellFoundedLT.conditionallyCompleteLinearOrderBot` (`ConditionallyCompleteLattice/Defs.lean:163`) have no GT twins. 106 files mention `WellFoundedLT`, 48 mention GT.
- `SuccOrder` (`Order/SuccPred/Basic.lean:50`) is primitive, `PredOrder` (62) generated; whole files are Succ-only (`SuccPred/Archimedean.lean`, `IntervalSucc.lean`, `LinearLocallyFinite.lean`, `Tree.lean`). 67 files vs 27.
- `Order/Atoms.lean` has **zero `to_dual` across 122 theorems**: `IsAtom`/`IsCoatom`, `IsAtomic`/`IsCoatomic`, `IsAtomistic`/`IsCoatomistic`, `IsStronglyAtomic`/`IsStronglyCoatomic` are all hand-doubled, bridged by decorative theorems (`isCoatomic_dual_iff_isAtomic:360`, `isAtomic_dual_iff_isCoatomic:365`, `isCoatomistic_dual_iff_isAtomistic:582`) playing the same role as the Injective one.
- `Order/Bounds/Basic.lean:142-190` — `IsCofinalFor.union_left`, `.union_right`, `DirectedOn.of_isCofinalFor`, `directedOn_union_iff` sit untagged inside an otherwise fully-tagged file, so they have no coinitial duals.

**API present on one side only:** `Fork.equivOfIsos` exists, `Cofork.equivOfIsos` doesn't (`Shapes/Equalizers.lean`). `Cofan.isColimitTrans` has no `Fan.isLimitTrans`. `Sigma.isoColimit`/`mapIso`/`reindex` lack the `_hom_ι`/`_inv_ι` simp lemmas their `Pi.` counterparts have. `KernelFork.app_one` has no `CokernelCofork.app_zero`. `IsPullback.paste_twist_right`, `iff_exists_over_iso`, `isoOverPullback`, `of_over_iso` are pullback-only.

**Which side is "primitive" flips arbitrarily between axes.** `SupSet` is primitive and `InfSet` is `@[to_dual existing]` (`Order/SetNotation.lean:44,50`); same for `CompleteSemilatticeSup`/`Inf` (`CompleteLattice/Defs.lean:60,70`). But `OrderTop` is primitive and `OrderBot` generated (`BoundedOrder/Basic.lean:40,46`) — which flips the handedness: Sup is primitive on one axis while Top-duals-to-Bot on the other. No principle picks these; it's history.

**Yoneda:** `coyoneda` *is* derived — `abbrev coyoneda : Cᵒᵖ ⥤ C ⥤ Type v₁ := yoneda.flip` (`Yoneda.lean:89`) — and its API still had to be restated by hand: its own `fullyFaithful` (199), `preimage` (212), `coyoneda_full` (215), `coyoneda_faithful` (218), plus two `unif_hint`s. **Definitional derivation didn't buy the lemmas.** File mentions: 299 yoneda vs 101 coyoneda.

### 2.7 duality that isn't a string substitution

The `to_dual` dictionary (`Tactic/Translate/ToDual.lean:151-236`) is the best single artifact of where mathlib's naming isn't symmetric: `glb↔LUB`, `cofinal↔Coinitial`, `lfp↔Gfp`, `epigraph↔Hypograph`. Below it, `abbreviationDict` (240) exists purely for names no rule generates: `wellFoundedLT↔WellFoundedGT`, `galoisInsertion↔GaloisCoinsertion`, `leftOrdContinuous↔RightOrdContinuous`, `succColimit↔SuccLimit`, `neTop↔NeBot`. `"mono"` is commented out with the note that it "can also refer to monotone". Argument order diverges too: `sup_le` needs `(reorder := a b c)` to reach `le_inf`, and primes swap sides — `le_of_sup_eq'` ↦ `le_of_inf_eq`, `le_of_sup_eq` ↦ `le_of_inf_eq'` (`Order/Lattice.lean:193-194`).

In Limits, where nothing enforces it, the divergences are worse: `kernel.isoKernel` vs `cokernel.cokernelIso` (noun order flipped), `kernel.lift_map` vs `cokernel.map_desc`, `kernel.ofCompIso` vs `cokernel.ofIsoComp`, `pullback.mapDesc` vs `pushout.mapLift` (desc/lift cross-named). `IsPushout.of_id_fst`/`of_id_snd` (`Pullback/IsPullback/Basic.lean:681,683`) keep the limit-side `fst`/`snd` names though the rest of the pushout API uses `inl`/`inr`. And `IsPushout.isLimitFork` (783) **returns an `IsColimit`** — an outright misnomer. Smaller one in Order: `isStronglyAtomic_dual_iff_is_stronglyCoatomic` (`Order/Atoms.lean:504`) has a stray snake_case `is_`.

### 2.8 `Classical.choice` is load-bearing in the limit API too

Worth noting where §3.5 meets this section: `HasLimit`/`HasColimit` are `Prop` classes wrapping `Nonempty (LimitCone F)` / `Nonempty (ColimitCocone F)` (`HasLimits.lean:84, 647`), and the actual cone is recovered by `getLimitCone` / `getColimitCocone` = `Classical.choice <| HasColimit.exists_colimit` (~655). So "this diagram has a limit" is deliberately propositional (to keep it a well-behaved class) and every *use* of the limit object goes through global choice. Both halves of the duplication pay that toll independently.

### 2.9 the shape of it

Duality isn't missing from mathlib — it was implemented four times as an afterthought, each time at a different layer. `Opposite` and `MulOpposite` put it in the types and pay `unop_op` traffic forever. `OrderDual` puts it in a synonym, which is free but can't express categorical op. `to_dual` gives up on types entirely and does it in the metaprogram — which works best of the four and is visibly eating the others, but can only express duals that are *syntactic* flips, which is exactly why `Monotone`↔`Antitone` is out of reach and why `IsColimit.op` had its proof typed twice. And because none of the four is defined in terms of the others, the one genuine identification that exists (`orderDualEquivalence`) is a curiosity used three times rather than a load-bearing fact.

**[speculation]** "migration in progress" is inferred from the untagged islands (`Order/Atoms.lean`, the `IsCofinalFor` block, all of `Limits/Opposites.lean`) — git history was not read, only that both mechanisms coexist at this commit. Also unclear: the `("decidableSucc", "DecidablePred")` dictionary entry (`ToDual.lean:257`) appears to collide with the ordinary `DecidablePred`, and neither `DecidableSucc` nor a local `DecidablePred` turns up in `Order/SuccPred/`. Not covered at all: `Limits/Preserves/` and `Limits/Constructions/`.

---

## 3. universes and the logic layer

### 3.1 the `Category.{v, u}` convention

`class Category (obj : Type u) : Type max u (v+1) extends CategoryStruct.{v} obj` — `CategoryTheory/Category/Basic.lean:234`. Two independent universe parameters, and the file's own `library_note «category theory universes»` (line 37) spells out the convention: `v` (morphisms) is declared *before* `u` (objects) everywhere, because `u` is inferrable from `C` and `v` never is. Hence the comment `-- morphism levels before object levels` at the top of file after file (`CategoryTheory/Yoneda.lean:38`, `Limits/HasLimits.lean:67`). **A naming convention doing the work a foundation should**: the ordering of universe binders is load-bearing so that `Category.{v} C` elaborates. 2745 hand-written `Category.{`.

`LargeCategory` and `SmallCategory` (264/268) are not classes but `abbrev`s pinning `v = u` and `v = u+1`. So "small" vs "large" isn't a property in this design — it's a universe coincidence. The mathematically meaningful distinction (is the collection of objects a set?) is encoded as an arithmetic relation between two otherwise-unrelated universe variables.

Second-order cost: lines 82-114 are a whole further library note about `@[univ_out_params]`. Lean's typeclass cache treats any universe parameter not occurring in the input types as an *output* and erases it from the cache key; for `Category.{v} C`, `Small.{w} α`, `HasLimitsOfSize.{v₁,u₁} C`, `UnivLE.{u,v}` that's wrong, because the universe *is the question*. 28 declarations carry `@[univ_out_params]` purely to switch that off, and `UnivLE` is called out as having "no input parameters at all". Pure foundations leak; nothing mathematical is being said.

**Where the hom-universe leaks hardest:** `Quiver.Hom : V → V → Type v` (`Combinatorics/Quiver/Basic.lean:40`) forces hom-*types*, never hom-*Sorts*. So a preorder-as-category can't use `a ≤ b` directly. `CategoryTheory/Category/Preorder.lean:42` says it outright: "Because we don't allow morphisms to live in `Prop`, we have to define `X ⟶ Y` as `ULift (PLift (X ≤ Y))`", with `homOfLE`/`leOfHom` (63, 78) existing solely to un/wrap the double lift. `Discrete` repeats it (`CategoryTheory/Discrete/Basic.lean:79`): `Hom X Y := ULift (PLift (X.as = Y.as))`, where the module doc (18-24) explains the `PLift` is because Prop homs are disallowed and the *extra* `ULift` is so `Discrete α` can be a `SmallCategory` rather than landing a universe up. Two wrappers, two different non-mathematical reasons. `Discrete` is also a one-field `structure` rather than a type synonym (50) with the comment "Otherwise there is too much API leakage" — a nominal wrapper existing to stop instance resolution bleeding between `α` and `Discrete α`.

`uliftCategory` (`Category/Basic.lean:401`) is explicitly *not* a global instance "because of a diamond when `C` is a preordered type": the ULift-category and the preorder-category on `ULift α` are different-but-equal, so the lift can't be installed globally.

### 3.2 `ULift` / `Small` / `Shrink` — three answers to one question

`ULift.{v} (α : Type u) : Type (max u v)` can only *raise*, and only to a `max`. You can never land in an arbitrary `Type w`. That's why `Small` exists: `class Small (α : Type v) : Prop where equiv_small : ∃ S : Type w, Nonempty (α ≃ S)` (`Logic/Small/Defs.lean:37`), with `Shrink α := Classical.choose …` (49) and `noncomputable def equivShrink` (55). "This type is no bigger than universe w" is a Prop; the small model comes back only via global choice. **Lowering is noncomputable by construction.**

Two smells right there. `small_max` (91) is commented "Due to leanprover/lean4#2297, this is useless as an instance" — and `Logic/UnivLE.lean` exists *entirely* to route around that bug: `class UnivLE : Prop where small (α : Type u) : Small.{v} α`, with the docstring (28-42) admitting the definition was weakened from `∀ α : Type max u v` to `∀ α : Type u`, and noting the two aren't provably equivalent "because in Lean's type theory, while `max u v` is at least as big as `u` and `v`, it could be bigger than both!"

That's a genuine foundational arbitrariness: **Lean's universe algebra doesn't decide whether `max` is a least upper bound**, so a real mathematical statement (is `Type v` cofinal in `Type max u v`?) becomes an assumption. `CategoryTheory/UnivLE.lean:39` then proves `UnivLE.{max u v, v} ↔ (uliftFunctor.{u,v}).EssSurj` — the universe-theoretic axiom is exactly an essential-surjectivity statement about a functor whose only job is lifting.

**Duplication forced by lifting.** 241 files mention `ULift`, and sixteen exist for nothing but lifting: `Order/ULift.lean`, `Control/ULift.lean`, `Data/ULift.lean`, `Logic/Function/ULift.lean`, `Algebra/{Field,Group,Ring,GroupWithZero,Module,Regular}/ULift.lean`, `CategoryTheory/Category/ULift.lean`, `CategoryTheory/Limits/Preserves/Ulift.lean`, plus per-concrete-category `Algebra/Category/Grp/Ulift.lean`, `Algebra/Category/ModuleCat/Ulift.lean`, `Topology/Category/TopCat/ULift.lean`. `Algebra/Group/ULift.lean` alone is ~23 instances, `Order/ULift.lean` 17 — each restating a structure `ULift.down` already transports.

`Control/ULiftable.lean` (doc, 19-27) names the root: "`Option.{u}` and `Option.{v}` are not one function applied to two universe names but one polymorphic definition instantiated twice", so nothing transports. An entire typeclass exists to simulate transport across universe instantiations.

**Category-theoretic lifting is worse.** `CategoryTheory/Category/ULift.lean` needs *three* constructions because objects and morphisms lift independently: `uliftCategory` (objects), `ULiftHom` (morphisms — `def ULiftHom (C : Type u) : Type u := let _ := ULift.{w} C; C`, line 83, with a dead `let` purely to pin the universe), and `AsSmall.{w} D := ULift.{max w v} D` (149) for both. Each with its own functor pair, equivalence, and `objEquiv`. `ULiftHomULiftCategory.equivCongrLeft` (202) has a docstring saying it's needed because a *categorical* equivalence does not give the type-level bijection on functor categories — "so needs special treatment."

**Yoneda comes in three copies.** `CategoryTheory/Yoneda.lean` module doc (10-18): `yoneda : C ⥤ Cᵒᵖ ⥤ Type v₁`, `uliftYoneda : C ⥤ Cᵒᵖ ⥤ Type (max w v₁)` (65), and `shrinkYoneda.{w} : C ⥤ Cᵒᵖ ⥤ Type w` in `CategoryTheory/ShrinkYoneda.lean` (needing `LocallySmall`, hence noncomputable). Same functor, three universe placements, three APIs. Each needs hand-written `unif_hint`s — four at `Yoneda.lean:41,47,68,74` — because the elaborator won't see through `ULift (Y ⟶ X)` on its own.

**Smallness bifurcates.** `EssentiallySmall` (objects) and `LocallySmall` (homs) at `CategoryTheory/EssentiallySmall.lean:44,95`, whose one real theorem (`essentiallySmall_iff`, 226) is that essential smallness = small skeleton + locally small. `ShrinkHoms C` (134) is a type synonym existing just to carry a `Category.{w}` instance with `Shrink`ed homs, all noncomputable (165-189), with helpers `toShrinkHoms`/`fromShrinkHoms` whose docstrings are literally "Help the typechecker" (145, 149). And `HasLimits` is only `abbrev HasLimits C := HasLimitsOfSize.{v,v} C` (`Limits/HasLimits.lean:115`), with `hasLimitsOfSizeShrink` (628) as transport machinery.

### 3.3 `Type u` vs `Sort u`

~27,465 `Type*` against 1,469 `Sort*`. Mathlib is a `Type` library with a thin Sort-polymorphic logic shell.

Sort-polymorphic: `Equiv` (`Logic/Equiv/Defs.lean:69`), `Subtype`, `Nonempty`, `Subsingleton`, `Unique` (`Logic/Unique.lean:56`), `Finite` (`Data/Finite/Defs.lean:101`). But the moment you need a product, sum, sigma, or `Set`, you fall to `Type`: `Set α := α → Prop` takes `α : Type u` (`Data/Set/Defs.lean:50`), `Finset` and `Fintype` are `Type*` (`Data/Finset/Defs.lean:75`, `Data/Fintype/Defs.lean:57`).

So `Data/Subtype.lean` is `Sort*` for 200 lines and then opens a fresh namespace at 208 with `variable {α : Type*}` and the comment "Some facts about sets, which require that `α` is a type" — just for `Subtype.coe_prop`/`val_prop`. `Logic/Equiv/Basic.lean` is the same: file-level `Sort*` at 37, then `Type*` islands at 58, 186, 542, 943, 994, each gated by `Sum`/`Prod` appearing.

The Sort-level duplicates exist and are effectively abandoned: `PProd` in 12 files, `PSum` 11, `PSigma` 43, `PLift` 50 — against `Prod`/`Sum`/`Sigma` everywhere. `Equiv.plift` is Sort-polymorphic while `Equiv.ulift {α : Type v}` is not (`Logic/Equiv/Defs.lean:441,446`) — the same lemma, split because `ULift` and `PLift` are separately-declared primitives. `Equiv.punitEquivPUnit : PUnit.{v} ≃ PUnit.{w}` (~541) exists because the unit type at two universes is two types.

The sharpest statement of the split is the `Finite` docstring (`Data/Finite/Defs.lean:73-95`): `Finite` allows instances for all `p : Prop`, "which is not allowed by `Fintype` due to universe constraints" — and that is given as the reason `Finite α` is **not** defined as `Nonempty (Fintype α)`. The Prop version isn't the truncation of the data version; it's a parallel definition that happens to coincide.

### 3.4 Prop / Bool / Decidable — three flavors of one notion

`Finset.filter` (`Data/Finset/Filter.lean:52`) puts the `DecidablePred` instance *into the term*, so two instances give propositionally-but-not-definitionally equal finsets. The patch is `Finset.filter_congr_decidable` (144), body `by congr`, commented as existing to fix decidability "inferred in 'the wrong way'". Multiset has the same family (`Data/Multiset/Filter.lean:53`, `Find.lean:97`, `Count.lean:104`) — `@[congr]` lemmas quantified over two instances of one predicate.

The cost reaches tactic infrastructure: `Lean/Meta/CongrTheorems.lean` defines a shadow class `FastSubsingleton` ("A version of `Subsingleton` with few instances. It should fail fast."), `instance {p : Prop} : FastSubsingleton (Decidable p)` at 122, plus `withSubsingletonAsFast`/`fastSubsingletonElim`. And `LinearAlgebra/Multilinear/Basic.lean:423,427` needs `simp +instances [Subsingleton.elim …]` — a dedicated simp flag for rewriting under instance arguments.

Mathlib ships *paired operations* differing only in decidability burden: `Finset.cons` exists because it "does not require `DecidableEq α`" unlike `insert` (`Data/Finset/Insert.lean:239`, also 64); `disjUnion` vs `union` likewise. The whole `Lattice (Finset α)` instance sits under `variable [DecidableEq α]` (`Data/Finset/Lattice/Basic.lean:57`, implementation note at 28) — Finset's lattice is a family indexed by irrelevant data. Tell-tale: `Finset.decidableMem [_h : DecidableEq α]` (`Data/Finset/Defs.lean:117`) and `decidableDforallFinset` (318) take instance binders never used in the body.

The Classical escape hatch then creates diamonds. Best specimen: `instance : Mul (MvPowerSeries σ R)` is defined under `letI := Classical.decEq σ` (`RingTheory/MvPowerSeries/Basic.lean:218`), so `coeff_mul` (221) ends with `rw [Subsingleton.elim (Classical.decEq σ) ‹DecidableEq σ›]` while `coeff_inv_aux` (`MvPowerSeries/Inverse.lean:75`) needs `cases Subsingleton.elim ‹DecidableEq σ› (Classical.decEq σ)` — opposite order, `cases` not `rw`, because one site needs definitional agreement and the other only propositional. 728 lines carry `open scoped Classical`; 316 mention `Classical.dec`/`decEq`/`propDecidable`. Two places admit the cost outright: `LinearAlgebra/FreeModule/Basic.lean:81` publishes a *global noncomputable* `DecidableEq` instance docstringed "There is no hope of computing this, but we add the instance anyway to avoid fumbling with `open scoped Classical`"; `FieldTheory/Finite/Polynomial.lean:174` has a TODO wishing for "suitable decidability assumptions".

`LinearOrder` (`Order/Defs/LinearOrder.lean:58-79`) bundles `toDecidableLE`, `toDecidableEq`, `toDecidableLT`, `min`, `max`, `compare` as *data*, each pinned by a proof field (`min_def`, `max_def`, `compare_eq_compareOfLessAndEq`) saying it's the canonical one. **Six data fields that `≤` already determines.** The bill: `LinearOrder.toPartialOrder_injective` (`Order/Basic.lean:472`) is ~25 lines with three `Subsingleton.elim`s and three `funext`s; `LinearOrder.lift` (770) `letI`s three instances; and the construction splits four ways — `lift`/`lift'`/`liftWithOrd`/`liftWithOrd'` (770/786/799/815) — differing only in which redundant fields you hand in.

Bool vs Prop: two adjacent `BooleanAlgebra` instances, `Prop.instBooleanAlgebra` with `compl := Not` and `Bool.instBooleanAlgebra` with `compl := not` (`Order/BooleanAlgebra/Defs.lean:126,134`), followed by three `rfl`-lemmas (141-146) identifying abstract with concrete. `Data/Bool/Basic.lean:48-60` is a family of bridge lemmas — one per connective per polarity — crossing the `= true` coercion, and line 126 carries the comment `-- TODO naming issue: these two `not` are different.` `Equiv.propEquivBool` (`Logic/Equiv/Defs.lean:~545`) is **noncomputable**, via `@decide p (Classical.propDecidable _)`: the two flavors are equivalent only classically.

**[speculation]** `Prop` has `instCompleteBooleanAlgebra` (`Order/CompleteBooleanAlgebra.lean:741`) and no obvious `Bool` counterpart was found, but `Data/Fintype/Order.lean` was not read, so "the Bool/Prop mirroring is incomplete at the complete-lattice level" is unverified. Also **[speculation]**: the `_h`-prefixed unused instance binders are presumed forced by an unused-argument linter, not confirmed.

### 3.5 `Classical.choice` and discarded constructive content

The Prop/data fork repeats, with a noncomputable bridge each time:

- `Nonempty` vs `Inhabited` — bridge shipped **three times with one body**: `Classical.inhabited_of_nonempty'`, `Nonempty.some`, `Classical.arbitrary` (`Logic/Nonempty.lean:81,85,89`), differing only in binder style. 252 `Classical.arbitrary` sites, 121 `Nonempty.some`.
- `Finite` vs `Fintype` — `Fintype.ofFinite` (`Data/Fintype/EquivFin.lean:179`, noncomputable), with a normative rule in the docstring: "Do not write noncomputable `Fintype` instances; instead write `Finite` instances."
- `Countable` vs `Encodable` — `Encodable.nonempty_encodable` (`Logic/Encodable/Basic.lean:402`).
- `Bijective` vs `Equiv` — `Equiv.ofBijective` (`Logic/Equiv/Defs.lean:820`, noncomputable).
- `IsUnit` vs `Mˣ` is sharpest: the *same* Prop is bridged twice, `IsUnit.unit` noncomputable via `Classical.choose` and `IsUnit.unit'` computable via the ambient junk-valued `⁻¹` (`Algebra/Group/Units/Defs.lean:~490,~561`). Identical content; the computability difference is entirely an artifact of whether a total `⁻¹` is in scope.

`Unique` is the inversion — data that's provably a Prop. `Logic/Unique.lean:52` says it's "implemented as a type, rather than a `Prop`-valued predicate, for good definitional properties of the default term", and ~136 then proves `Subsingleton (Unique α)`. The Prop truncation is written out by hand (`unique_iff_existsUnique` 62, `unique_iff_subsingleton_and_nonempty` 150), and `Unique.mk'` (141) can't be an instance because it'd loop. `Finsupp` is the same inversion in another key (`Data/Finsupp/Defs.lean:88`): a `support : Finset α` data field uniquely pinned by a proof field, so `DecidableEq α` isn't needed — and the file is still one big `noncomputable section` (80), as is all of `Algebra/Polynomial/Basic.lean` (66). Defeq bought, computability not.

Junk-value totalization: `Function.invFun` (`Logic/Function/Basic.lean:523`) has `[Nonempty α]` in the *signature* and a body using `Exists.choose` for the real branch and `Classical.arbitrary` for the junk branch — two classical uses in one definition, with the `Nonempty` hypothesis load-bearing at statement level. `Function.surjInv` (571) and `Function.extend` (829) repeat it; `Function.partialInv` (490) returns `Option α` and is *still* noncomputable, only because `∃ a, f a = b` goes through `Classical.propDecidable`. `Function.sometimes` (1104) exists purely to erase a dependency on a proof argument, consumed by `Tactic/Choose.lean`'s `mkSometimes` (31). The contrast case is `GroupWithZero`, which carries `inv_zero : (0:G₀)⁻¹ = 0` as a *class field* (`Algebra/GroupWithZero/Defs.lean:229`) — junk value as axiom rather than choice artifact, which is exactly what makes `IsUnit.unit'` computable.

Classical-in-proofs vs -in-statements: the policy is stated at `Logic/Basic.lean:235-254` (LEM/AC used freely; the `Decidable` namespace holds choice-free variants; don't introduce a `Decidable` argument a signature doesn't need). The mechanism is a wall of one-liners — `by_contradiction:226`, `by_cases:229`, `of_not_imp:265`, `not_imp_comm:271`, `imp_iff_not_or:355`, `not_imp_not:360`, `imp_or:384`, `peirce:392` — each `open scoped Classical in Decidable.foo`. **Every such theorem exists twice.**

Scale: 5825 `noncomputable def`, 1008 `noncomputable instance`, 1362 `noncomputable section` (so much noncomputability is declared per-file that the library largely *can't tell you* which definitions are essentially noncomputable); 2705 bare `classical` tactic calls, 679 `open scoped Classical`, 677 `Classical.choose`, 1782 `.choose_spec`. Concentration by directory: CategoryTheory 2261, Algebra 1801, RingTheory 968, Analysis 829. `ℝ` is the genuinely-essential case (`Data/Real/Basic.lean:489-524`: `linearOrder`, `instField`, `decidableLT/LE/Eq` all noncomputable).

**The sharpest pure-foundations item:** `ExistsUnique` (`Logic/ExistsUnique.lean:22`) unfolds to `∃ x, p x ∧ ∀ y, p y → y = x`, and extracting the witness *still* goes through `Exists.choose` (`ExistsUnique.choose_eq_iff:95`). Lean has **no definite-description operator separate from `Classical.choice`**, so provably-unique existence pays exactly the same noncomputability toll as arbitrary existence. **[speculation]** this is probably the cheapest single place a foundational change would recover real computational content, since uniqueness is already proved at every such site.

Counted-but-unexplained: 830 `Inhabited` instances against 157 `Nonempty` instances. **[speculation]** `Nonempty` is derivable from `Inhabited` by a core instance, so authors write the data version by default and quietly impose a canonical-default obligation on types with no canonical element.

---

## 4. the sameness zoo

### 4.1 `Equiv` is data, `Bijective` is a Prop, and the bridge costs choice

`Equiv` (`Logic/Equiv/Defs.lean:70`) bundles `toFun`, `invFun`, `left_inv`, `right_inv`. `Function.Bijective` is a plain predicate. The only way across is `Equiv.ofBijective` (`Defs.lean:820`), which is **noncomputable**. So "these two types are the same" has a constructive form and a classical form that are not interchangeable — and every algebraic flavor re-crosses that bridge itself.

Twelve separate `ofBijective` definitions: `MulEquiv.ofBijective` (`Algebra/Group/Equiv/Defs.lean:499`), `RingEquiv.ofBijective` (`Algebra/Ring/Equiv.lean:445`), `AlgEquiv.ofBijective` (`Algebra/Algebra/Equiv.lean:558`), `LinearEquiv.ofBijective` (`Algebra/Module/Submodule/Equiv.lean:185`), `LieEquiv` (`Algebra/Lie/Basic.lean:652`), `StarMulEquiv` (`Algebra/Star/MonoidHom.lean:336`), `StarRingEquiv` (`Star/StarRingHom.lean:441`), `StarAlgEquiv` (`Star/StarAlgHom.lean:1073`), `AffineEquiv` (`LinearAlgebra/AffineSpace/AffineEquiv.lean:204`), plus the `ContinuousLinearEquiv` variant (`Analysis/Normed/Operator/Banach.lean:431`). Each is "take the `Equiv.ofBijective`, re-prove the structure law for the inverse". Nothing in the `EquivLike`/`HomClass` layer captures it once.

### 4.2 the FunLike layer splits data from predicate inconsistently

`EmbeddingLike` (`Data/FunLike/Embedding.lean:135`) is a `Prop` class *over* `FunLike`, single field `injective'`. `EquivLike` (`Data/FunLike/Equiv.lean`) is **not** a Prop class, does **not** extend `FunLike`, and carries `inv : E → β → α` as data; `FunLike` is derived from it (`EquivLike.toFunLike`, priority 100), `EmbeddingLike` after that. So in one hierarchy "injective" is a property mixin and "bijective" is a data field. The asymmetry is deliberate (constructive inverse) but it means `EmbeddingLike`-style and `EquivLike`-style reasoning can't be uniform — and the docstring on `coe_injective'` admits the field shape is chosen for proof convenience, not for the math ("mathematically equivalent to either of the coercions being injective, but the `inv` hypothesis makes this easier to prove with `congr'`").

Same split bundled: `Function.Embedding` (`Logic/Embedding/Basic.lean:25`) bundles fn + *proof*; `Equiv` bundles fn + *another fn* + proofs. Two bundling strategies in one family.

### 4.3 three different conventions for "the structure condition on an equivalence"

The cleanest arbitrary choice in this area. Take an `Equiv`, add a compatibility condition — mathlib picks a different shape each time:

- **one direction, derive the other**: `MulEquiv` (`Algebra/Group/Equiv/Defs.lean:75`) `extends M ≃ N, M →ₙ* N` — only `map_mul'` forward; `MulEquiv.symm` (285) has to *prove* `symm_map_mul`. Same for `IsometryEquiv` (`Topology/MetricSpace/Isometry.lean:360`), single field `isometry_toFun`.
- **iff form**: `RelIso` (`Order/RelIso/Basic.lean:558`) has `map_rel_iff' : s (toEquiv a) (toEquiv b) ↔ r a b`; `OrderIso` is just `abbrev OrderIso α β := ((· ≤ ·)) ≃r ((· ≤ ·))` (`Order/Hom/Basic.lean:105`).
- **both directions as data**: `Homeomorph` (`Topology/Homeomorph/Defs.lean:43`) carries **both** `continuous_toFun` and `continuous_invFun`, because continuity of the inverse genuinely isn't derivable.

Only the third has a mathematical reason. Order could have used the Homeomorph shape (monotone both ways); topology could have used an iff (`IsOpen (f ⁻¹' s) ↔ IsOpen s`). The choice is a per-area convention, not forced.

### 4.4 `*EquivClass` doesn't cover the zoo, and isn't named consistently

Sixteen `*EquivClass`/`*IsoClass` classes, two of which are the doc-comment examples `MyIsoClass`/`CoolerIsoClass` in `Data/FunLike/Equiv.lean`. (The `*Hom` side has the same noise: `MyHom`/`CoolerHom` in `Data/FunLike/Basic.lean` are tutorial fixtures, not maths.) The real ones: `MulEquivClass`, `AddEquivClass` (`Group/Equiv/Defs.lean:98,62`), `RingEquivClass` (`Ring/Equiv.lean:86`), `SemilinearEquivClass` (`Module/Equiv/Defs.lean:86`, with `LinearEquivClass` an `abbrev` over it), `AlgEquivClass` (`Algebra/Equiv.lean:46`), `OrderIsoClass` (`Order/Hom/Basic.lean:130`), `StarRingEquivClass`, `NonUnitalAlgEquivClass`, `SemilinearIsometryEquivClass`, `BialgEquivClass`, `CoalgEquivClass`, `ContinuousAlgEquivClass`, `ContinuousSemilinearEquivClass`, `DilationEquivClass`.

Missing from that list: **`Homeomorph` has no `*EquivClass`** — it has `HomeomorphClass` (`Topology/Homeomorph/Defs.lean:457`), differently named; **`RelIso` has none at all** (`Order/RelIso/Basic.lean` gives `RelHomClass` + a bare `EquivLike` instance, ~583-593); `IsometryEquiv` likewise has none — instead `IsometryClass` (`Topology/MetricSpace/Isometry.lean:298`) sits on **`FunLike`**, i.e. it's a class about arbitrary maps, with equiv-ness added by a separate `EquivLike` instance plus `IsometryClass.toHomeomorphClass` (333).

So structurally identical situations get: `FooEquivClass` extending the hom class, `FooClass` on `EquivLike`, `FooClass` on `FunLike`, or nothing. **Three naming schemes and four placements.**

### 4.5 the parent-order of the bundled structures isn't consistent

- `MulEquiv extends M ≃ N, M →ₙ* N` — equiv first.
- `LinearEquiv extends LinearMap σ M M₂, M ≃+ M₂` (`Module/Equiv/Defs.lean:49`) — hom first, and **no `Equiv` parent at all**. `LinearEquiv.toEquiv` is a *def* (143, `e.toAddEquiv.toEquiv`), not a projection. So `MulEquiv.toEquiv` is a field and `LinearEquiv.toEquiv` is a derived function, and the `rfl`-lemma sets around them differ accordingly (`LinearEquiv.coe_toEquiv_symm` at 274 is `rfl` only because of the routing).
- `AlgEquiv extends A ≃ B, A ≃* B, A ≃+ B, A ≃+* B` (`Algebra/Equiv.lean:31`) — **four** parents, all carrying the same underlying function, needing four `attribute [nolint docBlame]` lines right after.
- `RingEquiv extends R ≃ S, R ≃* S, R ≃+ S` (`Ring/Equiv.lean:70`) — three.

The class layer doesn't mirror the structure layer either: `RingEquivClass` (`Ring/Equiv.lean:86`) extends **only** `MulEquivClass` and re-declares `map_add` as a fresh field, then gets `AddEquivClass` back via a manual `instance (priority := 100) toAddEquivClass := { h with }`. Multiplication is a parent, addition is a field, symmetry patched afterwards.

### 4.6 the same ~15 lemmas restated per flavor

Mechanical count: **41 separate `symm_symm` declarations**, ~25 `self_trans_symm`, 18 files declaring `refl_apply`. Sample of the `symm_symm` set: `Logic/Equiv/Defs.lean:303`, `Algebra/Group/Equiv/Defs.lean:302`, `Algebra/Ring/Equiv.lean:259`, `Algebra/Module/Equiv/Defs.lean:516`, `Algebra/Algebra/Equiv.lean:276`, `Order/Hom/Basic.lean:853`, `Order/RelIso/Basic.lean:672`, `Algebra/Lie/Basic.lean:601` and `:985`, `Algebra/Star/StarAlgHom.lean:759`, `Algebra/Order/Hom/Ring.lean:385`, `MeasureTheory/MeasurableSpace/Embedding.lean:258`, `ModelTheory/Basic.lean:548`, `Analysis/Normed/Operator/LinearIsometry.lean:659`, `Data/PEquiv.lean:127`, `Logic/Equiv/PartialEquiv.lean:292`. Nearly all are `:= rfl`. Same for `apply_symm_apply`, `symm_apply_apply`, `trans_apply`, `coe_trans`, `refl_symm`, `symm_trans_self`. `MulEquiv` at least routes its bodies through `e.toEquiv.…` (322-369) — so the *proofs* are shared, but the *statements* are all re-declared, which is what matters for simp-set size and for a reader.

### 4.7 automorphism groups: one instance body, four copies, each flipping `trans`

`Equiv.trans` is diagrammatic (`e₁.trans e₂` applies `e₁` first). Every `Aut` group therefore inverts it by hand:

- `Equiv.Perm.instMul` (`Algebra/Group/End.lean:69`): `mul f g := Equiv.trans g f`
- `MulAut` `instance : Group` (`End.lean:648`): `mul g h := MulEquiv.trans h g`
- `RingAut` `instance : Group` (`Algebra/Ring/Aut.lean:40`): `mul g h := RingEquiv.trans h g`
- `CategoryTheory.Aut` `instance : Group` (`CategoryTheory/Endomorphism.lean:133`): `mul x y := Iso.trans y x`

Four byte-identical-up-to-renaming bodies (`mul_assoc := (trans_assoc _ _ _).symm`, `one_mul := trans_refl`, `inv_mul_cancel := self_trans_symm`). `MulAut`/`RingAut` are `abbrev`s for `M ≃* M` / `RingEquiv R R`, so they aren't even new types.

Two places do connect the bundled and unbundled pictures: `Equiv.Perm.equivUnitsEnd : Perm α ≃* Units (Function.End α)` (`End.lean`, just after `permGroup`) and `CategoryTheory.Aut.unitsEndEquivAut : (End X)ˣ ≃* Aut X` (`Endomorphism.lean:~145`). So "automorphism group = units of the endomorphism monoid" is **proved twice, in two languages, after the group structure has already been built from scratch both times**.

### 4.8 `Units` / `IsUnit` vs `Iso` / `IsIso` — the same pair, twice, unrelated

`Units` (`Algebra/Group/Units/Defs.lean:49`) is a structure with `val`, `inv`, `val_inv`, `inv_val`. `Iso` (`CategoryTheory/Iso.lean:53`) is a structure with `hom`, `inv`, `hom_inv_id`, `inv_hom_id`. The same four fields, one for monoids and one for categories, with **no formal link** — a monoid *is* a one-object category, but mathlib does not define `Units M` as `Aut (single object)`.

The predicate versions mirror each other and share the defect: `IsUnit a := ∃ u : Mˣ, ↑u = a` (`Units/Defs.lean:364`) — defined by reference to the bundled version; `IsIso f` (`Iso.lean:238`) is `∃ inv, f ≫ inv = 𝟙 ∧ inv ≫ f = 𝟙`, and getting the inverse back is `noncomputable def inv := Classical.choose I.1` (`Iso.lean:250`), with `asIso` (274) also noncomputable. So the round trip data → Prop → data loses computability in the category case but not in the monoid case (`IsUnit.unit` names an actual `Mˣ`). Two encodings of "there exists an inverse", differing in whether they're choice-free, with no shared theory.

### 4.9 concrete-category isos: the same bridge, ~14 times

"An iso in the category of Xs is the same as an X-equiv", hand-written per category: `MulEquiv.toMonCatIso` / `monCatIsoToMulEquiv` / `mulEquivIsoMonCatIso` (`Algebra/Category/MonCat/Basic.lean:429,457,471`) plus the `CommMonCat` copies (441, 463); `MulEquiv.toGrpIso`, `groupIsoToMulEquiv`, `mulEquivIsoGroupIso` (`Grp/Basic.lean:505,527,546`) plus `CommGrp` copies (515, 535, 557); `MulEquiv.toMagmaCatIso` / `toSemigrpIso` and inverses (`Semigrp/Basic.lean:379,393,404,410`); `semiRingCatIsoToRingEquiv`, `ringCatIsoToRingEquiv`, `commSemiRingCatIsoToRingEquiv`, `commRingCatIsoToRingEquiv` (`Ring/Basic.lean:732,736,740,744`, each with its own `_toRingHom` simp lemma at 747-756); `linearEquivIsoModuleIso` (`ModuleCat/Basic.lean:302`) and `linearEquivIsoModuleIsoₛ` (`ModuleCat/Semi.lean:274`); `GrpWithZero.Iso.mk` (`Algebra/Category/GrpWithZero.lean:85`).

A general fact *is* available — `ConcreteCategory.isIso_iff_bijective`, used ~20 places across AlgebraicGeometry — but it yields bijectivity, not the bundled equiv, so the bundled bridge stays manual.

### 4.10 "transfer structure along an equivalence", fifteen times

`Equiv`'s own docstring points at `Algebra/Group/TransferInstance.lean` and `Algebra/Module/TransferInstance.lean`. There are fifteen such files: `Algebra/{Group,Ring,Field,Algebra,Star,GroupWithZero,Module}/TransferInstance.lean`, `Algebra/Group/Action/`, `Algebra/GroupWithZero/Action/`, `Analysis/Normed/{Field,Module,Ring}/`, `Topology/{MetricSpace,Homeomorph}/`, `Topology/Algebra/Module/`. Each re-does "pull the operations back along `e`, then prove the axioms". And `Group/TransferInstance.lean` notes (~33) that it deliberately avoids `Equiv.symm`/`DFunLike.coe` in favour of raw `toFun`/`invFun` "so unification has to do less unfolding" — the abstraction gets peeled off exactly where it would cost.

---

## 5. quotients: normal subgroups, ideals, congruences

A **partial, live migration**, not a settled design.

- `QuotientGroup` genuinely *is* a `Con` now — `QuotientGroup.con N` with `toSetoid := leftRel N` (`GroupTheory/QuotientGroup/Defs.lean`), and `Quotient.group` is `inferInstanceAs <| Group (delta% QuotientGroup.con N).Quotient`. But the join is by **definitional unfolding**, not by an equivalence — hence the `delta%` and `leftRel`'s `implicit_reducible` attribute as scar tissue.
- The correspondence *is* proved, as order isos: `Subgroup.orderIsoCon : {N // N.Normal} ≃o Con G` (`QuotientGroup/Defs.lean:~220`) and `TwoSidedIdeal.orderIsoRingCon : TwoSidedIdeal R ≃o RingCon R` (`RingTheory/TwoSidedIdeal/Basic.lean:108`). Mathlib doesn't just live with the duplication — it proves the bridges and keeps both APIs.
- `Ideal.Quotient` is the ragged one: the *carrier* is `Submodule.hasQuotient`, the *ring structure* comes from `Ideal.Quotient.ringCon` via `RingCon`, but `Ideal.Quotient.lift` (`RingTheory/Ideal/Quotient/Defs.lean:144`) is hand-assembled from `QuotientAddGroup.lift` + `Quotient.inductionOn₂'` rather than `RingCon.lift`. **Two universal properties in one file.** Below it sits a literal regression test: `example : (ring I).toAddCommGroup = Submodule.Quotient.addCommGroup I := by with_reducible_and_instances rfl`, commented "Sanity test to make sure no diamonds have emerged".
- `ModuleCon` exists (`Algebra/Module/Congruence/Defs.lean:31`) and `Submodule`'s quotient file never mentions it; the scalar instances there are rebuilt via `Function.Surjective.*` transport. General notion postdates the concrete one; the concrete one was never ported.
- `RingQuot` (`Algebra/RingQuot.lean`) defines its own `Rel`, proves `eqvGen_rel_eq : Relation.EqvGen (Rel r) = RingConGen.Rel r` (101) — **and then ignores it**, wrapping a bare `Quot` in a one-field structure and hand-building `Semiring`/`Ring`/`CommRing`/`Algebra` (213-308) plus hand-written `natCast`/`intCast` to dodge ℕ-algebra diamonds. The wrapper exists specifically to *block* defeq. It then proves `ringQuotEquivIdealQuotient` (~445) — bridge proved, duplication kept.
- **Seven independent first isomorphism theorems**: `Setoid.quotientKerEquivRange` (`Data/Setoid/Basic.lean:383`), `Con.quotientKerEquivRange` (`GroupTheory/Congruence/Basic.lean:190`), `QuotientGroup.quotientKerEquivRange` (`QuotientGroup/Basic.lean:134`, via `MulEquiv.ofBijective` — *not* via `Con`, even though the quotient under it is one), three in `RingTheory/Congruence/Hom.lean` (291, 421, 571), `RingHom.quotientKerEquivRange` (`Ideal/Quotient/Operations.lean:115`), `LinearMap.quotKerEquivRange` (`LinearAlgebra/Isomorphisms.lean:39`). That last carries an inline TODO admitting its `toAddEquiv` is knowingly *not* defeq to `QuotientAddGroup.quotientKerEquivRange`.
- The `Quot`/`Quotient` split costs an entire shadow API: `Data/Quot.lean:568-777` is `mk''`, `liftOn'`, `ind'`, `inductionOn'`/`₂`/`₃`, `hrecOn'`, `map'`, `sound'`, `exact'`, `eq'`, `eq''`, `out_eq'`, `mk_out'` — existing only because `Setoid` is an instance argument, with its own `-- TODO: this whole section can probably be replaced`. Downstream, `Con.one` and `Submodule.Quotient`'s `Zero` both carry near-identical comments about using `Quotient.mk''` to avoid non-defeq diamonds, cross-referencing each other.
- `Setoid` is the primitive — `Con`, `AddCon`, `RingCon`, `SMulCon`, `ModuleCon`, `LatticeCon` all `extends Setoid`. But `Setoid` and `Con` each get a **hand-written** `CompleteLattice` (`Data/Setoid/Basic.lean:185`, `Congruence/Defs.lean:360`) rather than one transported along the inclusion. And `Setoid.Partition.orderIso : Setoid α ≃o Partitions α` (`Data/Setoid/Partition.lean:272`) proves relations and partitions are the same lattice while both APIs stay fully populated.

---

## 6. where the ad-hoc structure actually comes from

Sorting the above by cause rather than by subject. The first three are forced; the last three are not.

### 6.1 forced: definitional equality is the real currency, and it isn't transitive through abstraction

The dominant cause. In a system where `rfl` is load-bearing for thousands of downstream proofs, defining X as an instance of a general Y is only free if `X` and `Y` are *definitionally* equal — and instantiating a general definition almost never preserves that. So mathlib defines the concrete thing, defines the general thing, proves the bridge, and keeps both. Evidence: `MonCat.Hom` wrapping `MonoidHom` for no mathematical reason (§1.3); the "duplicate the `ConcreteCategory` simp lemmas... keep them for `dsimp`" comment (§1.3); the diamond regression `example` in `Ideal/Quotient/Defs.lean` (§5); `RingQuot`'s wrapper existing specifically to *block* defeq (§5); `delta%`, `implicit_reducible`, `Quotient.mk''`; and 5591 `set_option backward.isDefEq.respectTransparency false` across 1539 files (§2.5).

This also explains why so much derivable content is stored as *data*: `npow`/`zpow`/`div`/`sub` in the group hierarchy (§1.6), six redundant fields in `LinearOrder` (§3.4). They're overridable so instances can dodge defeq diamonds. The data isn't there because the maths needs it.

### 6.2 forced: the foundation doesn't give the primitives the maths wants

Specific, citable gaps rather than general complaint:

- **No definite description separate from choice.** `ExistsUnique` still extracts via `Exists.choose` (§3.5), so uniqueness buys nothing computationally.
- **`max` on universes isn't a least upper bound** (or at least isn't known to be), so cofinality becomes the `UnivLE` assumption (§3.2).
- **`ULift` can only raise, and only to a `max`**, so lowering needs `Small` + `Classical.choose` and is noncomputable by construction (§3.2). Universe-instantiated definitions don't transport, hence `ULiftable` (§3.2).
- **Morphisms may not live in `Prop`** (`Quiver.Hom : V → V → Type v`), so preorders-as-categories and `Discrete` both carry `ULift (PLift _)` wrappers (§3.1).
- **Reducibility can't be changed after definition** (Lean 4 vs Lean 3), which is exactly why `MulOpposite` became a structure and `OrderDual` did not (§2.1).

### 6.3 forced-ish: performance and elaborator behaviour shaping the maths

`FunLike` is unbundled because of discrimination-tree lookup cost, and its `outParam`s are there to see through type synonyms and because it's "slightly faster" (§1.8). `NPow` exists only because a structure can't extend `Pow M ℕ` and `Pow M ℤ` at once (§1.6). The `Category.{v, u}` binder *ordering* is a convention required for elaboration (§3.1), and `@[univ_out_params]` exists to defeat a typeclass-cache heuristic (§3.1). `Discrete` is a structure rather than a synonym to stop "API leakage" (§3.1). None of these are mathematical statements, and all of them are visible in the shape of the definitions.

### 6.4 not forced: arbitrary convention, varying by area

- Three different shapes for "the structure condition on an equivalence" — forward-only, iff, or both-directions — where only the Homeomorph case is mathematically compelled (§4.3).
- Three naming schemes and four placements for the equiv-class layer (`FooEquivClass` / `FooClass` on `EquivLike` / `FooClass` on `FunLike` / nothing) (§4.4).
- Inconsistent parent ordering in the equiv structures, with `LinearEquiv` alone having no `Equiv` parent (§4.5).
- `RingEquivClass` making multiplication a parent and addition a field, then patching symmetry back (§4.5).
- `of` as an `abbrev` in the Grp family and as a constructor name in the Ring family, needing a repeated delaborator hack (§1.3).
- `RingHom`'s four redundant parents, chosen "in order to put the fields in a sensible order" (§1.7).
- Orientation choices carried forever: `SingleObj` composition as reversed multiplication (§1.4), `Equiv.trans` diagrammatic so all four `Aut` groups flip it by hand (§4.7).

### 6.5 not forced: the general notion exists, downstream, and is never used upstream

The recurring structural failure. In every case the identification is *proved*:

| the general thing | the concrete thing built anyway | the bridge, proved and unused |
| --- | --- | --- |
| one-object category | `Monoid` / `Group` classes | `SingleObj.mapHom`, `SingleObj.toEnd`, `SingleObj.toCat` |
| monoid object in a monoidal category | `MonCat`, `GrpCat`, `CommGrpCat` | `monTypeEquivalenceMon` &c., four by hand |
| `Additive` type synonym | the entire `to_additive` doubling | `groupAddGroupEquivalence` |
| ℤ-modules | `AddCommGrpCat` | `forget₂ (ModuleCat ℤ) AddCommGrpCat` is an equivalence |
| `RelHomClass` | `OneHomClass`, `MulHomClass`, … (49 `*HomClass`) | — (never attempted for algebra) |
| units of `End` | `Perm`, `MulAut`, `RingAut`, `Aut` group instances | `equivUnitsEnd`, `unitsEndEquivAut` |
| `Con` / `RingCon` / `ModuleCon` | `QuotientGroup`, `Ideal.Quotient`, `Submodule.Quotient`, `RingQuot` | `Subgroup.orderIsoCon`, `orderIsoRingCon`, `eqvGen_rel_eq` |
| limits in `Cᵒᵖ` | the whole colimit half of `HasLimits.lean` | `Limits/Opposites.lean`, 96 conversion decls |
| `Projective (op J)` | `Injective/Basic.lean`, 374 lines | `injective_iff_projective_op`, used once |
| `Xᵒᵈ ≌ Xᵒᵖ` | `OrderDual` and `Opposite` as separate devices | `orderDualEquivalence`, used three times |
| `Setoid` lattice | `Con` lattice, hand-written | `Setoid.Partition.orderIso` |
| `Equiv` + structure law | 12 hand-written `ofBijective`s, 15 `TransferInstance` files | — |

Seven first isomorphism theorems (§5), 41 `symm_symm`s (§4.6), ~14 hand-written concrete-category iso bridges (§4.9), every hom family re-proving it forms a category without saying "category" (§1.7).

Add to this the duality picture (§2): four unrelated mechanisms, the one real bridge between two of them (`orderDualEquivalence`) used three times, `injective_iff_projective_op` used exactly once — three lines after it's stated. The bridges aren't just downstream; several are decorative.

### 6.6 the one thing that suggests it's tractable, and its ceiling

`to_dual` (2025) is a real counterexample to "this is just how it has to be": order duality went from hand-written to 2703 mechanised uses, and has started reaching into `CategoryTheory/` (466 uses, 24 files). `to_additive` does the same at 16273. A *syntactic* translation over a duplicated API is clearly achievable.

But it's also evidence for the diagnosis, and it has a visible ceiling. A translation tool is what you build when the two sides couldn't be made the *same object* in the first place — and it only reaches duals that are syntactic flips. 221 declarations are tagged `to_dual none` (no dual exists); 221 more are `to_dual existing` (the generated name was wrong, a human linked them); `Monotone`↔`Antitone` is permanently out of reach because a constant can't have two duals; and the `abbreviationDict` (`Tactic/Translate/ToDual.lean:240`) is a hand-maintained list of names the rules can't derive (`galoisInsertion↔GaloisCoinsertion`, `neTop↔NeBot`, `glb↔LUB`…). The naming asymmetry it's papering over is itself the residue of the two sides never having been one thing.

---

