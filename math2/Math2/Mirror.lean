prelude
import Math2.Compound

universe u v w

variable {Ob : Sort u}

/-- Path reversal, with a slot-swap on the generating shape supplied. -/
noncomputable def Path.reverseWith {H K : Ob → Ob → Sort v} (sw : ∀ {a b}, H a b → K b a)
    {a b : Ob} (p : Path H a b) : Path K b a :=
  Path.rec (motive := fun x _ => Path K x a) Path.nil
    (fun _ e ih => Path.append (Path.single (sw e)) ih) p

noncomputable def Path.reverse {H : Ob → Ob → Sort v} {a b : Ob} (p : Path H a b) :
    Path (fun x y => H y x) b a :=
  Path.reverseWith (fun e => e) p

theorem Path.reverseWith_append {H K : Ob → Ob → Sort v} (sw : ∀ {a b}, H a b → K b a)
    {a b c : Ob} (p : Path H a b) (q : Path H b c) :
    Eq (Path.reverseWith sw (Path.append p q))
      (Path.append (Path.reverseWith sw q) (Path.reverseWith sw p)) :=
  Path.rec (motive := fun _ q => Eq (Path.reverseWith sw (Path.append p q))
      (Path.append (Path.reverseWith sw q) (Path.reverseWith sw p)))
    (Eq.symm ((Root.free_lawful K).unit_l (Path.reverseWith sw p)))
    (fun q' e ih => Eq.trans (congrArg (fun x => Path.append (Path.single (sw e)) x) ih)
      (Eq.symm ((Root.free_lawful K).assoc (Path.single (sw e)) (Path.reverseWith sw q')
        (Path.reverseWith sw p))))
    q

theorem Path.reverse_reverse {H : Ob → Ob → Sort v} {a b : Ob} (p : Path H a b) :
    Eq (Path.reverse (Path.reverse p)) p :=
  Path.rec (motive := fun x (p : Path H a x) => @Eq (Path H a x) (Path.reverse (Path.reverse p)) p)
    (Eq.refl _)
    (fun p' e ih => Eq.trans
      (Path.reverseWith_append (fun e => e) (Path.single (H := fun x y => H y x) e) (Path.reverse p'))
      (congrArg (fun x => Path.append x (Path.single e)) ih))
    p

/-- `op` and `free` commute, up to path reversal. -/
noncomputable def Root.free_op (H : Ob → Ob → Sort v) :
    IsoId (Root.free H).op (Root.free (fun a b => H b a)) where
  to := fun p => Path.reverse p
  inv := fun p => Path.reverse p
  inv_to := fun p => Path.reverse_reverse p
  to_inv := fun p => Path.reverse_reverse p

/-- `op` and `lawify` commute: the congruences generate the same quotient. -/
theorem Root.Cong.op_sound (R : Root Ob) {a b : Ob} {f g : R.op.Hom a b}
    (h : R.op.Cong a b f g) : Eq (Quot.mk (R.Cong b a) f) (Quot.mk (R.Cong b a) g) :=
  Root.Cong.rec (R := R.op) (motive := fun a b f g _ => Eq (Quot.mk (R.Cong b a) f) (Quot.mk (R.Cong b a) g))
    (fun f g h => Eq.symm (Quot.sound (Root.Cong.assoc (R := R) h g f)))
    (fun f => Quot.sound (Root.Cong.unit_r (R := R) f))
    (fun f => Quot.sound (Root.Cong.unit_l (R := R) f))
    (fun g _ ih => congrArg (fun q => Root.lawify.comp R (Quot.mk _ g) q) ih)
    (fun {_a _b _c} f {_g _g'} _ ih => congrArg (fun q => Root.lawify.comp R q (Quot.mk _ f)) ih)
    h

noncomputable def Root.lawifyOpTo (R : Root Ob) {a b : Ob} (q : R.lawify.op.Hom a b) :
    R.op.lawify.Hom a b :=
  Quot.lift (fun f => Quot.mk (R.op.Cong a b) f) (fun _ _ h => Root.Cong.op_sound R.op h) q

noncomputable def Root.lawifyOpInv (R : Root Ob) {a b : Ob} (q : R.op.lawify.Hom a b) :
    R.lawify.op.Hom a b :=
  Quot.lift (fun f => Quot.mk (R.Cong b a) f) (fun _ _ h => Root.Cong.op_sound R h) q

noncomputable def Root.lawify_op (R : Root Ob) : IsoId R.lawify.op R.op.lawify where
  to := fun q => Root.lawifyOpTo R q
  inv := fun q => Root.lawifyOpInv R q
  inv_to := fun q => Quot.ind (β := fun q => Eq (Root.lawifyOpInv R (Root.lawifyOpTo R q)) q)
    (fun _ => Eq.refl _) q
  to_inv := fun q => Quot.ind (β := fun q => Eq (Root.lawifyOpTo R (Root.lawifyOpInv R q)) q)
    (fun _ => Eq.refl _) q

/-- Largest sub-root on the op-mirror. -/
def Root.core (R : Root Ob) : Root Ob where
  Hom a b := Prod (R.Hom a b) (R.Hom b a)
  id a := ⟨R.id a, R.id a⟩
  comp f g := ⟨R.comp f.fst g.fst, R.comp g.snd f.snd⟩

theorem Root.core_op (R : Root Ob) : Eq R.op.core R.core.op := Eq.refl _

def Root.core_symm (R : Root Ob) : R.core.Symm := fun f => ⟨f.snd, f.fst⟩

def Root.core_incl (R : Root Ob) : Fun R.core R := ⟨fun a => a, fun f => f.fst⟩

/-- The laws of the core are the laws paired with their `op` images. -/
theorem Root.Lawful.core {R : Root Ob} (L : R.Lawful) : R.core.Lawful :=
  ⟨fun f g h => Prod.mk_eq (L.assoc f.fst g.fst h.fst) (Eq.symm (L.assoc h.snd g.snd f.snd)),
   fun f => Prod.mk_eq (L.unit_l f.fst) (L.unit_r f.snd),
   fun f => Prod.mk_eq (L.unit_r f.fst) (L.unit_l f.snd)⟩

/-- Prop twin of the core. -/
def Root.core₀ (R : Root.{u, 0} Ob) : Root Ob where
  Hom a b := And (R.Hom a b) (R.Hom b a)
  id a := ⟨R.id a, R.id a⟩
  comp f g := ⟨R.comp f.left g.left, R.comp g.right f.right⟩

theorem Root.core₀_op (R : Root.{u, 0} Ob) : Eq R.op.core₀ R.core₀.op := Eq.refl _
theorem Root.core₀_symm (R : Root.{u, 0} Ob) : R.core₀.Symm := fun f => ⟨f.right, f.left⟩
theorem Root.core₀_lawful (R : Root.{u, 0} Ob) : R.core₀.Lawful := Root.Lawful.ofProp _

/-- Smallest extension onto the op-mirror: free on the shape and its opposite. -/
noncomputable def Root.symClosure (R : Root Ob) : Root Ob :=
  Root.free (fun a b => Sum (R.Hom a b) (R.Hom b a))

noncomputable def Root.symClosure_symm (R : Root Ob) : R.symClosure.Symm :=
  fun p => Path.reverseWith
    (fun {a b} s => Sum.rec (motive := fun _ => Sum (R.Hom b a) (R.Hom a b))
      (fun f => Sum.inr f) (fun g => Sum.inl g) s) p

def Root.symClosure_unit (R : Root Ob) : Fun R R.symClosure :=
  ⟨fun a => a, fun f => Path.single (Sum.inl f)⟩

theorem Root.symClosure_lawful (R : Root Ob) : R.symClosure.Lawful := Root.free_lawful _

/-- Prop twin of the symmetric closure. -/
def Root.symClosure₀ (R : Root.{u, 0} Ob) : Root Ob :=
  Root.free₀ (fun a b => Or (R.Hom a b) (R.Hom b a))

theorem Root.symClosure₀_symm (R : Root.{u, 0} Ob) : R.symClosure₀.Symm :=
  fun {a _} p => Path₀.rec (motive := fun x _ => Path₀ (fun a b => Or (R.Hom a b) (R.Hom b a)) x a)
    Path₀.nil
    (fun _ e ih => Path₀.append (Path₀.single (Or.rec (fun f => Or.inr f) (fun g => Or.inl g) e)) ih)
    p

theorem Root.symClosure₀_lawful (R : Root.{u, 0} Ob) : R.symClosure₀.Lawful :=
  Root.Lawful.ofProp _
