prelude
import Math2.Free

universe u v

variable {Ob : Sort u}

/-- The reflection: swap the two slots. -/
def Root.op (R : Root Ob) : Root Ob where
  Hom a b := R.Hom b a
  id := R.id
  comp f g := R.comp g f

theorem Root.op_op (R : Root Ob) : Eq R.op.op R := Eq.refl R

/-- The op-mirror condition: a property at `v = 0`, structure above. -/
def Root.Symm (R : Root Ob) := ∀ {a b}, R.Hom a b → R.Hom b a

def Root.Symm.op {R : Root Ob} (s : R.Symm) : R.op.Symm := fun f => s f
