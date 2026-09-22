prelude
import Math2.Grid

universe u u' v

variable {Ob : Sort u} {Ob' : Sort u'}

/-- Change of value base along `Sort v → Prop`. -/
def Root.trunc (R : Root Ob) : Root Ob where
  Hom a b := Trunc (R.Hom a b)
  id a := Trunc.mk (R.id a)
  comp := fun f g =>
    Trunc.rec (fun f' => Trunc.rec (fun g' => Trunc.mk (R.comp f' g')) g) f

theorem Root.trunc_op (R : Root Ob) : Eq R.op.trunc R.trunc.op := Eq.refl _

theorem Root.trunc_lawful (R : Root Ob) : R.trunc.Lawful := Root.Lawful.ofProp _

theorem Root.trunc_free (H : Ob → Ob → Sort v) {a b : Ob} :
    (Root.free H).trunc.Hom a b → (Root.free₀ (fun a b => Trunc (H a b))).Hom a b :=
  fun t => Trunc.rec (fun p =>
    Path.rec (motive := fun x _ => Path₀ (fun a b => Trunc (H a b)) a x)
      Path₀.nil (fun _ e ih => Path₀.cons ih (Trunc.mk e)) p) t

theorem Root.free_trunc (H : Ob → Ob → Sort v) {a b : Ob} :
    (Root.free₀ (fun a b => Trunc (H a b))).Hom a b → (Root.free H).trunc.Hom a b :=
  fun p => Path₀.rec (motive := fun x _ => Trunc (Path H a x)) (Trunc.mk Path.nil)
    (fun _ e ih => Trunc.rec (fun q => Trunc.rec (fun e' => Trunc.mk (Path.cons q e')) e) ih) p

/-- Change of value base along `Prop → Sort v`. -/
def Root.lift (R : Root.{u, 0} Ob) : Root Ob where
  Hom a b := Lift.{0, v} (R.Hom a b)
  id a := Lift.up (R.id a)
  comp := fun f g => Lift.up (R.comp f.down g.down)

theorem Root.lift_op (R : Root.{u, 0} Ob) : Eq R.op.lift R.lift.op := Eq.refl _

theorem Root.lift_lawful (R : Root.{u, 0} Ob) : R.lift.Lawful :=
  ⟨fun _ _ _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _⟩

/-- Round trips of the value base change: `trunc ∘ lift` is the identity on homs,
`lift ∘ trunc` only has the unit. -/
theorem Root.trunc_lift (R : Root.{u, 0} Ob) {a b : Ob} :
    R.lift.trunc.Hom a b → R.Hom a b := Trunc.lift
theorem Root.trunc_lift_inv (R : Root.{u, 0} Ob) {a b : Ob} :
    R.Hom a b → R.lift.trunc.Hom a b := Trunc.lift_inv
def Root.lift_trunc_unit (R : Root Ob) : Fun R R.trunc.lift :=
  ⟨fun a => a, fun f => Lift.up (Trunc.mk f)⟩

/-- Change of object base along `f`: restriction. -/
def Root.reindex (f : Ob' → Ob) (R : Root Ob) : Root Ob' where
  Hom a b := R.Hom (f a) (f b)
  id a := R.id (f a)
  comp g h := R.comp g h

theorem Root.reindex_op (f : Ob' → Ob) (R : Root Ob) :
    Eq (R.op.reindex f) (R.reindex f).op := Eq.refl _

theorem Root.Lawful.reindex {R : Root Ob} (L : R.Lawful) (f : Ob' → Ob) :
    (R.reindex f).Lawful :=
  ⟨fun g h k => L.assoc g h k, fun g => L.unit_l g, fun g => L.unit_r g⟩

def Root.reindex_fun (f : Ob' → Ob) (R : Root Ob) : Fun (R.reindex f) R := ⟨f, fun g => g⟩
