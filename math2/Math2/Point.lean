prelude
import Math2.Free

universe u v w

/-! Free constructions at slot count 0 (a bare `Sort`) and 1 (a family), each as a
Prop/Type twin, the split forced by the same universe rule as `Eq`/`Discrete`. -/

/-- Free on no generators, zero slots. -/
inductive Empty : Sort (max 1 u) where
inductive False : Prop where

def Empty.elim {α : Sort v} (e : Empty.{u}) : α := Empty.rec (motive := fun _ => α) e
def False.elim {α : Sort v} (h : False) : α := False.rec (motive := fun _ => α) h

/-- Free on one generator, zero slots. -/
inductive Unit : Sort (max 1 u) where
  | unit : Unit
inductive True : Prop where
  | intro : True

/-- Free on two generating types, zero slots: the coproduct. -/
inductive Sum (α : Sort u) (β : Sort v) : Sort (max 1 u v) where
  | inl : α → Sum α β
  | inr : β → Sum α β
inductive Or (a b : Prop) : Prop where
  | inl : a → Or a b
  | inr : b → Or a b

/-- Free on one generating type, zero slots, across the value base: `Sort → Prop`
and `Prop → Sort`. -/
inductive Trunc (α : Sort u) : Prop where
  | mk : α → Trunc α
structure Lift (α : Sort u) : Sort (max 1 u v) where
  up ::
  down : α

/-- Total space of a family: the fibred presentation at one slot. -/
structure Sigma {α : Sort u} (β : α → Sort v) : Sort (max 1 u v) where
  fst : α
  snd : β fst
inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p

/-- Total space of a constant family: the product. -/
structure Prod (α : Sort u) (β : Sort v) : Sort (max 1 u v) where
  fst : α
  snd : β
structure And (a b : Prop) : Prop where
  left : a
  right : b

theorem Prod.mk_eq {α : Sort u} {β : Sort v} {a a' : α} {b b' : β}
    (h₁ : Eq a a') (h₂ : Eq b b') : Eq (Prod.mk a b) (Prod.mk a' b') :=
  Eq.rec (motive := fun x _ => Eq (Prod.mk a b) (Prod.mk x b')) (congrArg (Prod.mk a) h₂) h₁

/-! Twins correspond under truncation, both directions. -/

theorem Trunc.empty : Trunc Empty.{u} → False := fun t => Trunc.rec (fun e => Empty.elim e) t
theorem Trunc.empty_inv : False → Trunc Empty.{u} := fun f => False.elim f
theorem Trunc.unit : Trunc Unit.{u} → True := fun _ => True.intro
theorem Trunc.unit_inv : True → Trunc Unit.{u} := fun _ => Trunc.mk Unit.unit
theorem Trunc.sum {α : Sort u} {β : Sort v} : Trunc (Sum α β) → Or (Trunc α) (Trunc β) :=
  fun t => Trunc.rec (fun s => Sum.rec (fun a => Or.inl (Trunc.mk a)) (fun b => Or.inr (Trunc.mk b)) s) t
theorem Trunc.sum_inv {α : Sort u} {β : Sort v} : Or (Trunc α) (Trunc β) → Trunc (Sum α β) :=
  fun o => Or.rec (fun ta => Trunc.rec (fun a => Trunc.mk (Sum.inl a)) ta)
    (fun tb => Trunc.rec (fun b => Trunc.mk (Sum.inr b)) tb) o
theorem Trunc.sigma {α : Sort u} {β : α → Sort v} :
    Trunc (Sigma β) → Exists (fun a => Trunc (β a)) :=
  fun t => Trunc.rec (fun s => Exists.intro s.fst (Trunc.mk s.snd)) t
theorem Trunc.sigma_inv {α : Sort u} {β : α → Sort v} :
    Exists (fun a => Trunc (β a)) → Trunc (Sigma β) :=
  fun e => Exists.rec (fun a tb => Trunc.rec (fun b => Trunc.mk (Sigma.mk a b)) tb) e
theorem Trunc.prod {α : Sort u} {β : Sort v} : Trunc (Prod α β) → And (Trunc α) (Trunc β) :=
  fun t => Trunc.rec (fun p => And.mk (Trunc.mk p.fst) (Trunc.mk p.snd)) t
theorem Trunc.prod_inv {α : Sort u} {β : Sort v} : And (Trunc α) (Trunc β) → Trunc (Prod α β) :=
  fun h => Trunc.rec (fun a => Trunc.rec (fun b => Trunc.mk (Prod.mk a b)) h.right) h.left
theorem Trunc.lift {p : Prop} : Trunc (Lift.{0, u} p) → p := fun t => Trunc.rec (fun l => l.down) t
theorem Trunc.lift_inv {p : Prop} : p → Trunc (Lift.{0, u} p) := fun h => Trunc.mk (Lift.up h)

/-! `Trunc ⊣ Lift`, as the two transposition maps. -/

theorem Trunc.adj {α : Sort u} {p : Prop} (f : α → Lift.{0, v} p) : Trunc α → p :=
  fun t => Trunc.rec (fun a => (f a).down) t
def Trunc.adj_inv {α : Sort u} {p : Prop} (g : Trunc α → p) : α → Lift.{0, v} p :=
  fun a => Lift.up (g (Trunc.mk a))

/-! The fibred presentation of a root: its total space of arrows, and composition over the
pullback. -/

structure Arr {Ob : Sort u} (R : Root.{u, v} Ob) : Sort (max 1 u v) where
  src : Ob
  tgt : Ob
  hom : R.Hom src tgt

def Arr.compose {Ob : Sort u} {R : Root Ob}
    (c : Sigma (fun p : Prod (Arr R) (Arr R) => Eq p.fst.tgt p.snd.src)) : Arr R :=
  Arr.mk c.fst.fst.src c.fst.snd.tgt
    (R.comp c.fst.fst.hom
      (Eq.rec (motive := fun x _ => R.Hom x c.fst.snd.tgt) c.fst.snd.hom (Eq.symm c.snd)))

def Arr.unit {Ob : Sort u} (R : Root Ob) (a : Ob) : Arr R := Arr.mk a a (R.id a)
