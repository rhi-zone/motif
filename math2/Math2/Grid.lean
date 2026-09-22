prelude
import Math2.Lawful
import Math2.Point

universe u u' u'' v v' v''

variable {Ob : Sort u} {Ob' : Sort u'} {Ob'' : Sort u''}

/-- A map of roots. Laws (preservation of `id` and `comp`) are not part of it. -/
structure Fun (R : Root Ob) (S : Root Ob') where
  obj : Ob → Ob'
  map : ∀ {a b}, R.Hom a b → S.Hom (obj a) (obj b)

def Fun.id (R : Root Ob) : Fun R R := ⟨fun a => a, fun f => f⟩

def Fun.comp {R : Root Ob} {S : Root Ob'} {T : Root Ob''} (F : Fun R S) (G : Fun S T) :
    Fun R T :=
  ⟨fun a => G.obj (F.obj a), fun f => G.map (F.map f)⟩

def Fun.op {R : Root Ob} {S : Root Ob'} (F : Fun R S) : Fun R.op S.op :=
  ⟨F.obj, fun f => F.map f⟩

/-- Isomorphism of two roots on one `Ob`, identity on objects. -/
structure IsoId (R S : Root Ob) where
  to : ∀ {a b}, R.Hom a b → S.Hom a b
  inv : ∀ {a b}, S.Hom a b → R.Hom a b
  inv_to : ∀ {a b} (f : R.Hom a b), Eq (inv (to f)) f
  to_inv : ∀ {a b} (g : S.Hom a b), Eq (to (inv g)) g

def IsoId.symm {R S : Root Ob} (i : IsoId R S) : IsoId S R :=
  ⟨i.inv, i.to, i.to_inv, i.inv_to⟩

/-- The root applied to its own instances at fixed `Ob`. -/
def Root.grid (Ob : Sort u) : Root (Root Ob) where
  Hom R S := Fun R S
  id := Fun.id
  comp := fun F G => Fun.comp F G

theorem Root.grid_lawful (Ob : Sort u) : (Root.grid.{u, v} Ob).Lawful :=
  ⟨fun _ _ _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _⟩

/-- The root applied to all its instances at once, objects varying. -/
def Root.grid' : Root (Sigma (fun Ob : Sort u => Root.{u, v} Ob)) where
  Hom X Y := Fun X.snd Y.snd
  id X := Fun.id X.snd
  comp := fun F G => Fun.comp F G

theorem Root.grid'_lawful : Root.grid'.{u, v}.Lawful :=
  ⟨fun _ _ _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _⟩

/-- The two representables at an object. -/
def Root.yoneda (R : Root Ob) (d : Ob) : Fun R.op Root.pi :=
  ⟨fun a => R.Hom a d, fun f g => R.comp f g⟩

def Root.coyoneda (R : Root Ob) (d : Ob) : Fun R Root.pi :=
  ⟨fun a => R.Hom d a, fun f g => R.comp g f⟩

/-- Counit of free ⊣ forget: fold a path by composition. -/
noncomputable def Root.free_counit (R : Root Ob) : Fun (Root.free R.Hom) R :=
  ⟨fun a => a, fun {a _} p => Path.rec (motive := fun x _ => R.Hom a x) (R.id a)
    (fun _ e ih => R.comp ih e) p⟩

/-- Unit of the lawfulness reflection. -/
noncomputable def Root.lawify_unit (R : Root Ob) : Fun R R.lawify :=
  ⟨fun a => a, fun f => Quot.mk _ f⟩
