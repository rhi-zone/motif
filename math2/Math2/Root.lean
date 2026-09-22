prelude

universe u v

/-- Code-generator markers. `unsafe`, so no safe declaration can refer to them; the
compiler needs them to exist to emit code for anything. -/
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type

/-- The root. `Hom` is a family of value-objects over pairs of objects, with an identity on
the diagonal and a composition. No laws: nothing at this point can state one.
The value coordinate is the universe level `v`: `v = 0` is the turnstile / relation reading,
`v > 0` the quiver-with-composition reading. -/
structure Root (Ob : Sort u) where
  Hom : Ob → Ob → Sort v
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c

/-- The bare shape `Hom : A → A → V`. `Root.Hom` is the forgetful map onto it. -/
def Shape (Ob : Sort u) := Ob → Ob → Sort v

/-- The ambient instance: objects are types, `Hom A B` is the function type.
At `u = 0` it is entailment between propositions. -/
def Root.pi : Root (Sort u) where
  Hom A B := A → B
  id _ := fun x => x
  comp := fun {A B C} (f : A → B) (g : B → C) => fun x => g (f x)

/-- Free root on no generators at `V = Prop`: the least reflexive relation.
Its exact form is what the kernel's quotient primitive requires. -/
inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

theorem Eq.symm {α : Sort u} {a b : α} (h : Eq a b) : Eq b a :=
  Eq.rec (motive := fun x _ => Eq x a) (Eq.refl a) h

theorem Eq.trans {α : Sort u} {a b c : α} (h₁ : Eq a b) (h₂ : Eq b c) : Eq a c :=
  Eq.rec (motive := fun x _ => Eq a x) h₁ h₂

theorem congrArg {α : Sort u} {β : Sort v} {a b : α} (f : α → β) (h : Eq a b) :
    Eq (f a) (f b) :=
  Eq.rec (motive := fun x _ => Eq (f a) (f x)) (Eq.refl (f a)) h

/-- Equality as a root. -/
def Root.eq (Ob : Sort u) : Root Ob where
  Hom := Eq
  id := Eq.refl
  comp := fun h₁ h₂ => Eq.trans h₁ h₂

/- `init_quot` only takes effect in an import-free module, so the quotient primitive is
unlocked here, directly after its prerequisite `Eq`. -/
init_quot

/-- The one axiom shipped with the kernel's quotient primitive. -/
axiom Quot.sound {α : Sort u} {r : α → α → Prop} {a b : α} :
    r a b → Eq (Quot.mk r a) (Quot.mk r b)
