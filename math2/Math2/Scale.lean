prelude
import Math2.Lawful

universe u v w

variable {Ob : Sort u}

set_option linter.checkUnivs false in
/-- Vertical scaling: every hom carries a root of its own. -/
structure Root2 (Ob : Sort u) where
  base : Root.{u, v} Ob
  two : ∀ a b, Root.{v, w} (base.Hom a b)

/-- Outer reflection. -/
def Root2.op (X : Root2 Ob) : Root2 Ob := ⟨X.base.op, fun a b => X.two b a⟩

/-- Inner reflection. -/
def Root2.co (X : Root2 Ob) : Root2 Ob := ⟨X.base, fun a b => (X.two a b).op⟩

theorem Root2.op_op (X : Root2 Ob) : Eq X.op.op X := Eq.refl X
theorem Root2.co_co (X : Root2 Ob) : Eq X.co.co X := Eq.refl X
theorem Root2.op_co (X : Root2 Ob) : Eq X.op.co X.co.op := Eq.refl _

/-- Horizontal scaling, inverse direction: the root at one object. The one-element object
type available here is the object's own self-equality. -/
def Root.End (R : Root Ob) (a : Ob) : Root (Eq a a) where
  Hom _ _ := R.Hom a a
  id _ := R.id a
  comp f g := R.comp f g

theorem Root.End_op (R : Root Ob) (a : Ob) : Eq (R.op.End a) (R.End a).op := Eq.refl _

theorem Root.Lawful.End {R : Root Ob} (L : R.Lawful) (a : Ob) : (R.End a).Lawful :=
  ⟨fun f g h => L.assoc f g h, fun f => L.unit_l f, fun f => L.unit_r f⟩
