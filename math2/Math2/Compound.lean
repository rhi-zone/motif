prelude
import Math2.Grid

universe u u' v v' w

variable {Ob : Sort u} {Ob' : Sort u'}

/-- The dependent product of a family of roots on one `Ob`. -/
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

/-- Binary product of roots. -/
def Root.prod (R : Root Ob) (S : Root Ob') : Root (Prod Ob Ob') where
  Hom p q := Prod (R.Hom p.fst q.fst) (S.Hom p.snd q.snd)
  id p := ⟨R.id p.fst, S.id p.snd⟩
  comp f g := ⟨R.comp f.fst g.fst, S.comp f.snd g.snd⟩

theorem Root.prod_op (R : Root Ob) (S : Root Ob') : Eq (R.prod S).op (R.op.prod S.op) :=
  Eq.refl _

theorem Root.Lawful.prod {R : Root Ob} {S : Root Ob'} (L : R.Lawful) (M : S.Lawful) :
    (R.prod S).Lawful :=
  ⟨fun f g h => Prod.mk_eq (L.assoc f.fst g.fst h.fst) (M.assoc f.snd g.snd h.snd),
   fun f => Prod.mk_eq (L.unit_l f.fst) (M.unit_l f.snd),
   fun f => Prod.mk_eq (L.unit_r f.fst) (M.unit_r f.snd)⟩

def Root.prod_fst (R : Root Ob) (S : Root Ob') : Fun (R.prod S) R := ⟨Prod.fst, fun f => f.fst⟩
def Root.prod_snd (R : Root Ob) (S : Root Ob') : Fun (R.prod S) S := ⟨Prod.snd, fun f => f.snd⟩

/-- Homs of the binary coproduct of roots, by cases on both objects. The two hom universes
are merged, which needs the type-level lift. -/
def Root.sumHom (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') (x y : Sum Ob Ob') :
    Sort (max 1 v v') :=
  Sum.rec (motive := fun _ => Sort (max 1 v v'))
    (fun a => Sum.rec (motive := fun _ => Sort (max 1 v v'))
      (fun b => Lift.{v, v'} (R.Hom a b)) (fun _ => Empty.{max 1 v v'}) y)
    (fun a' => Sum.rec (motive := fun _ => Sort (max 1 v v'))
      (fun _ => Empty.{max 1 v v'}) (fun b' => Lift.{v', v} (S.Hom a' b')) y)
    x

noncomputable def Root.sumId (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') (x : Sum Ob Ob') :
    Root.sumHom R S x x :=
  Sum.rec (motive := fun x => Root.sumHom R S x x)
    (fun a => Lift.up (R.id a)) (fun a' => Lift.up (S.id a')) x

noncomputable def Root.sumComp (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') (x y z : Sum Ob Ob')
    (f : Root.sumHom R S x y) (g : Root.sumHom R S y z) : Root.sumHom R S x z :=
  Sum.rec (motive := fun x => ∀ y z, Root.sumHom R S x y → Root.sumHom R S y z →
      Root.sumHom R S x z)
    (fun a y z => Sum.rec (motive := fun y => ∀ z, Root.sumHom R S (Sum.inl a) y →
        Root.sumHom R S y z → Root.sumHom R S (Sum.inl a) z)
      (fun b z => Sum.rec (motive := fun z => Root.sumHom R S (Sum.inl a) (Sum.inl b) →
          Root.sumHom R S (Sum.inl b) z → Root.sumHom R S (Sum.inl a) z)
        (fun _ f g => Lift.up (R.comp f.down g.down))
        (fun _ _ g => g) z)
      (fun _ z f _ => Empty.rec (motive := fun _ => Root.sumHom R S (Sum.inl a) z) f) y z)
    (fun a' y z => Sum.rec (motive := fun y => ∀ z, Root.sumHom R S (Sum.inr a') y →
        Root.sumHom R S y z → Root.sumHom R S (Sum.inr a') z)
      (fun _ z f _ => Empty.rec (motive := fun _ => Root.sumHom R S (Sum.inr a') z) f)
      (fun b' z => Sum.rec (motive := fun z => Root.sumHom R S (Sum.inr a') (Sum.inr b') →
          Root.sumHom R S (Sum.inr b') z → Root.sumHom R S (Sum.inr a') z)
        (fun _ _ g => g)
        (fun _ f g => Lift.up (S.comp f.down g.down)) z) y z)
    x y z f g

/-- Binary coproduct of roots. -/
noncomputable def Root.sum (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') : Root (Sum Ob Ob') where
  Hom := Root.sumHom R S
  id := Root.sumId R S
  comp := fun {x y z} f g => Root.sumComp R S x y z f g

noncomputable def Root.sum_inl (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') : Fun R (R.sum S) :=
  ⟨Sum.inl, fun f => Lift.up f⟩
noncomputable def Root.sum_inr (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') : Fun S (R.sum S) :=
  ⟨Sum.inr, fun f => Lift.up f⟩

/-- `op` and `sum` commute up to the identity on homs, once both objects are known. -/
noncomputable def Root.sumOpTo (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') (x y : Sum Ob Ob')
    (f : Root.sumHom R S y x) : Root.sumHom R.op S.op x y :=
  Sum.rec (motive := fun x => ∀ y, Root.sumHom R S y x → Root.sumHom R.op S.op x y)
    (fun a y => Sum.rec (motive := fun y => Root.sumHom R S y (Sum.inl a) →
        Root.sumHom R.op S.op (Sum.inl a) y) (fun _ f => f) (fun _ f => f) y)
    (fun a' y => Sum.rec (motive := fun y => Root.sumHom R S y (Sum.inr a') →
        Root.sumHom R.op S.op (Sum.inr a') y) (fun _ f => f) (fun _ f => f) y)
    x y f

noncomputable def Root.sumOpInv (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') (x y : Sum Ob Ob')
    (f : Root.sumHom R.op S.op x y) : Root.sumHom R S y x :=
  Sum.rec (motive := fun x => ∀ y, Root.sumHom R.op S.op x y → Root.sumHom R S y x)
    (fun a y => Sum.rec (motive := fun y => Root.sumHom R.op S.op (Sum.inl a) y →
        Root.sumHom R S y (Sum.inl a)) (fun _ f => f) (fun _ f => f) y)
    (fun a' y => Sum.rec (motive := fun y => Root.sumHom R.op S.op (Sum.inr a') y →
        Root.sumHom R S y (Sum.inr a')) (fun _ f => f) (fun _ f => f) y)
    x y f

noncomputable def Root.sum_op (R : Root.{u, v} Ob) (S : Root.{u', v'} Ob') :
    IsoId (R.sum S).op (R.op.sum S.op) where
  to := fun {x y} f => Root.sumOpTo R S x y f
  inv := fun {x y} f => Root.sumOpInv R S x y f
  inv_to := fun {x y} f =>
    Sum.rec (motive := fun x => ∀ y (f : Root.sumHom R S y x),
        Eq (Root.sumOpInv R S x y (Root.sumOpTo R S x y f)) f)
      (fun a y => Sum.rec (motive := fun y => ∀ (f : Root.sumHom R S y (Sum.inl a)),
          Eq (Root.sumOpInv R S (Sum.inl a) y (Root.sumOpTo R S (Sum.inl a) y f)) f)
        (fun _ _ => Eq.refl _) (fun _ _ => Eq.refl _) y)
      (fun a' y => Sum.rec (motive := fun y => ∀ (f : Root.sumHom R S y (Sum.inr a')),
          Eq (Root.sumOpInv R S (Sum.inr a') y (Root.sumOpTo R S (Sum.inr a') y f)) f)
        (fun _ _ => Eq.refl _) (fun _ _ => Eq.refl _) y)
      x y f
  to_inv := fun {x y} f =>
    Sum.rec (motive := fun x => ∀ y (f : Root.sumHom R.op S.op x y),
        Eq (Root.sumOpTo R S x y (Root.sumOpInv R S x y f)) f)
      (fun a y => Sum.rec (motive := fun y => ∀ (f : Root.sumHom R.op S.op (Sum.inl a) y),
          Eq (Root.sumOpTo R S (Sum.inl a) y (Root.sumOpInv R S (Sum.inl a) y f)) f)
        (fun _ _ => Eq.refl _) (fun _ _ => Eq.refl _) y)
      (fun a' y => Sum.rec (motive := fun y => ∀ (f : Root.sumHom R.op S.op (Sum.inr a') y),
          Eq (Root.sumOpTo R S (Sum.inr a') y (Root.sumOpInv R S (Sum.inr a') y f)) f)
        (fun _ _ => Eq.refl _) (fun _ _ => Eq.refl _) y)
      x y f

theorem Root.Lawful.sum {R : Root.{u, v} Ob} {S : Root.{u', v'} Ob'}
    (L : R.Lawful) (M : S.Lawful) : (R.sum S).Lawful where
  assoc := fun {x y z w} f g h =>
    Sum.rec (motive := fun x => ∀ y z w (f : Root.sumHom R S x y) (g : Root.sumHom R S y z)
        (h : Root.sumHom R S z w),
        Eq (Root.sumComp R S x z w (Root.sumComp R S x y z f g) h)
          (Root.sumComp R S x y w f (Root.sumComp R S y z w g h)))
      (fun a y z w => Sum.rec (motive := fun y => ∀ z w (f : Root.sumHom R S (Sum.inl a) y)
          (g : Root.sumHom R S y z) (h : Root.sumHom R S z w),
          Eq (Root.sumComp R S (Sum.inl a) z w (Root.sumComp R S (Sum.inl a) y z f g) h)
            (Root.sumComp R S (Sum.inl a) y w f (Root.sumComp R S y z w g h)))
        (fun b z w => Sum.rec (motive := fun z => ∀ w (f : Root.sumHom R S (Sum.inl a) (Sum.inl b))
            (g : Root.sumHom R S (Sum.inl b) z) (h : Root.sumHom R S z w),
            Eq (Root.sumComp R S (Sum.inl a) z w (Root.sumComp R S (Sum.inl a) (Sum.inl b) z f g) h)
              (Root.sumComp R S (Sum.inl a) (Sum.inl b) w f (Root.sumComp R S (Sum.inl b) z w g h)))
          (fun c w => Sum.rec (motive := fun w => ∀ (f : Root.sumHom R S (Sum.inl a) (Sum.inl b))
              (g : Root.sumHom R S (Sum.inl b) (Sum.inl c)) (h : Root.sumHom R S (Sum.inl c) w),
              Eq (Root.sumComp R S (Sum.inl a) (Sum.inl c) w
                  (Root.sumComp R S (Sum.inl a) (Sum.inl b) (Sum.inl c) f g) h)
                (Root.sumComp R S (Sum.inl a) (Sum.inl b) w f
                  (Root.sumComp R S (Sum.inl b) (Sum.inl c) w g h)))
            (fun _ f g h => congrArg Lift.up (L.assoc f.down g.down h.down))
            (fun _ _ _ h => Empty.elim h) w)
          (fun _ _ _ g _ => Empty.elim g) z w)
        (fun _ _ _ f _ _ => Empty.elim f) y z w)
      (fun a' y z w => Sum.rec (motive := fun y => ∀ z w (f : Root.sumHom R S (Sum.inr a') y)
          (g : Root.sumHom R S y z) (h : Root.sumHom R S z w),
          Eq (Root.sumComp R S (Sum.inr a') z w (Root.sumComp R S (Sum.inr a') y z f g) h)
            (Root.sumComp R S (Sum.inr a') y w f (Root.sumComp R S y z w g h)))
        (fun _ _ _ f _ _ => Empty.elim f)
        (fun b' z w => Sum.rec (motive := fun z => ∀ w (f : Root.sumHom R S (Sum.inr a') (Sum.inr b'))
            (g : Root.sumHom R S (Sum.inr b') z) (h : Root.sumHom R S z w),
            Eq (Root.sumComp R S (Sum.inr a') z w (Root.sumComp R S (Sum.inr a') (Sum.inr b') z f g) h)
              (Root.sumComp R S (Sum.inr a') (Sum.inr b') w f (Root.sumComp R S (Sum.inr b') z w g h)))
          (fun _ _ _ g _ => Empty.elim g)
          (fun c' w => Sum.rec (motive := fun w => ∀ (f : Root.sumHom R S (Sum.inr a') (Sum.inr b'))
              (g : Root.sumHom R S (Sum.inr b') (Sum.inr c')) (h : Root.sumHom R S (Sum.inr c') w),
              Eq (Root.sumComp R S (Sum.inr a') (Sum.inr c') w
                  (Root.sumComp R S (Sum.inr a') (Sum.inr b') (Sum.inr c') f g) h)
                (Root.sumComp R S (Sum.inr a') (Sum.inr b') w f
                  (Root.sumComp R S (Sum.inr b') (Sum.inr c') w g h)))
            (fun _ _ _ h => Empty.elim h)
            (fun _ f g h => congrArg Lift.up (M.assoc f.down g.down h.down)) w) z w) y z w)
      x y z w f g h
  unit_l := fun {x y} f =>
    Sum.rec (motive := fun x => ∀ y (f : Root.sumHom R S x y),
        Eq (Root.sumComp R S x x y (Root.sumId R S x) f) f)
      (fun a y => Sum.rec (motive := fun y => ∀ (f : Root.sumHom R S (Sum.inl a) y),
          Eq (Root.sumComp R S (Sum.inl a) (Sum.inl a) y (Root.sumId R S (Sum.inl a)) f) f)
        (fun _ f => congrArg Lift.up (L.unit_l f.down)) (fun _ f => Empty.elim f) y)
      (fun a' y => Sum.rec (motive := fun y => ∀ (f : Root.sumHom R S (Sum.inr a') y),
          Eq (Root.sumComp R S (Sum.inr a') (Sum.inr a') y (Root.sumId R S (Sum.inr a')) f) f)
        (fun _ f => Empty.elim f) (fun _ f => congrArg Lift.up (M.unit_l f.down)) y)
      x y f
  unit_r := fun {x y} f =>
    Sum.rec (motive := fun x => ∀ y (f : Root.sumHom R S x y),
        Eq (Root.sumComp R S x y y f (Root.sumId R S y)) f)
      (fun a y => Sum.rec (motive := fun y => ∀ (f : Root.sumHom R S (Sum.inl a) y),
          Eq (Root.sumComp R S (Sum.inl a) y y f (Root.sumId R S y)) f)
        (fun _ f => congrArg Lift.up (L.unit_r f.down)) (fun _ f => Empty.elim f) y)
      (fun a' y => Sum.rec (motive := fun y => ∀ (f : Root.sumHom R S (Sum.inr a') y),
          Eq (Root.sumComp R S (Sum.inr a') y y f (Root.sumId R S y)) f)
        (fun _ f => Empty.elim f) (fun _ f => congrArg Lift.up (M.unit_r f.down)) y)
      x y f
