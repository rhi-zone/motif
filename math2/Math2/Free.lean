prelude
import Math2.Root

universe u v w

/-- Free root on no generators at `V = Type`. The kernel refuses one declaration covering
both `Prop` and `Type`, so this is `Eq`'s twin one level up. -/
inductive Discrete {α : Sort u} : α → α → Sort (max 1 v) where
  | refl (a : α) : Discrete a a

noncomputable def Root.discrete (Ob : Sort u) : Root Ob where
  Hom := Discrete
  id := Discrete.refl
  comp := fun {a _ _} p q => Discrete.rec (motive := fun x _ => Discrete a x) p q

/-- Free root on a shape at `V = Type`: paths. -/
inductive Path {Ob : Sort u} (H : Ob → Ob → Sort v) (a : Ob) : Ob → Sort (max 1 u v) where
  | nil : Path H a a
  | cons {b c : Ob} : Path H a b → H b c → Path H a c

/-- Unit of free ⊣ forget on shapes. -/
def Path.single {Ob : Sort u} {H : Ob → Ob → Sort v} {a b : Ob} (e : H a b) : Path H a b :=
  Path.cons Path.nil e

noncomputable def Path.append {Ob : Sort u} {H : Ob → Ob → Sort v} {a b c : Ob}
    (p : Path H a b) (q : Path H b c) : Path H a c :=
  Path.rec (motive := fun x _ => Path H a x) p (fun _ e ih => Path.cons ih e) q

noncomputable def Root.free {Ob : Sort u} (H : Ob → Ob → Sort v) : Root Ob where
  Hom := Path H
  id _ := Path.nil
  comp := fun p q => Path.append p q

/-- Free root on a shape at `V = Prop`: reflexive-transitive closure. -/
inductive Path₀ {Ob : Sort u} (H : Ob → Ob → Prop) (a : Ob) : Ob → Prop where
  | nil : Path₀ H a a
  | cons {b c : Ob} : Path₀ H a b → H b c → Path₀ H a c

theorem Path₀.single {Ob : Sort u} {H : Ob → Ob → Prop} {a b : Ob} (e : H a b) : Path₀ H a b :=
  Path₀.cons Path₀.nil e

theorem Path₀.append {Ob : Sort u} {H : Ob → Ob → Prop} {a b c : Ob}
    (p : Path₀ H a b) (q : Path₀ H b c) : Path₀ H a c :=
  Path₀.rec (motive := fun x _ => Path₀ H a x) p (fun _ e ih => Path₀.cons ih e) q

def Root.free₀ {Ob : Sort u} (H : Ob → Ob → Prop) : Root Ob where
  Hom := Path₀ H
  id _ := Path₀.nil
  comp := fun p q => Path₀.append p q
