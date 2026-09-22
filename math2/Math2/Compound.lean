prelude
import Math2.Lawful

universe u v w

variable {Ob : Sort u}

/-- The kernel's only compound: the dependent product of a family of roots on one `Ob`. -/
def Root.piFam {I : Sort w} (R : I → Root Ob) : Root Ob where
  Hom a b := ∀ i, (R i).Hom a b
  id a := fun i => (R i).id a
  comp f g := fun i => (R i).comp (f i) (g i)

theorem Root.piFam_op {I : Sort w} (R : I → Root Ob) :
    Eq (Root.piFam R).op (Root.piFam (fun i => (R i).op)) := Eq.refl _

private noncomputable def extApp {α : Sort u} {β : α → Sort v}
    (q : Quot (fun (f g : ∀ x, β x) => ∀ x, Eq (f x) (g x))) (x : α) : β x :=
  Quot.lift (fun f => f x) (fun _ _ h => h x) q

/-- Equality on a product is pointwise. -/
theorem funext {α : Sort u} {β : α → Sort v} {f g : ∀ x, β x} (h : ∀ x, Eq (f x) (g x)) :
    Eq f g :=
  congrArg extApp (@Quot.sound _ (fun (f g : ∀ x, β x) => ∀ x, Eq (f x) (g x)) f g h)

theorem Root.Lawful.piFam {I : Sort w} {R : I → Root Ob} (L : ∀ i, (R i).Lawful) :
    (Root.piFam R).Lawful :=
  ⟨fun f g h => funext (fun i => (L i).assoc (f i) (g i) (h i)),
   fun f => funext (fun i => (L i).unit_l (f i)),
   fun f => funext (fun i => (L i).unit_r (f i))⟩
