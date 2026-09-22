prelude
import Math2.Mirror

universe u v

/-- The one-loop shape on the one-point object type. -/
def Loop : Unit.{u} → Unit.{u} → Sort (max 1 u) := fun _ _ => Unit

/-- Free applied to free-on-one-point, at its one object. -/
def Nat : Sort (max 1 u) := (Root.free Loop.{u}).Hom Unit.unit Unit.unit

def Nat.zero : Nat.{u} := Path.nil
def Nat.succ (n : Nat.{u}) : Nat.{u} := Path.cons n Unit.unit
noncomputable def Nat.add (m n : Nat.{u}) : Nat.{u} := (Root.free Loop.{u}).comp m n

theorem Nat.add_assoc (a b c : Nat.{u}) : Eq (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) :=
  (Root.free_lawful Loop.{u}).assoc a b c
theorem Nat.zero_add (n : Nat.{u}) : Eq (Nat.add Nat.zero n) n := (Root.free_lawful Loop.{u}).unit_l n
theorem Nat.add_zero (n : Nat.{u}) : Eq (Nat.add n Nat.zero) n := (Root.free_lawful Loop.{u}).unit_r n

/-- Recursion on `Nat`, from path recursion by collapsing the one-point indices. -/
noncomputable def Nat.rec' {motive : Nat.{u} → Sort v} (z : motive Nat.zero)
    (s : ∀ n, motive n → motive (Nat.succ n)) (n : Nat.{u}) : motive n :=
  Path.rec (motive := fun x p =>
      Unit.rec (motive := fun x => Path Loop.{u} Unit.unit x → Sort v) (fun p => motive p) x p)
    z
    (fun {b c} p e ih =>
      Unit.rec (motive := fun b => ∀ c (p : Path Loop.{u} Unit.unit b) (e : Loop b c)
          (_ : Unit.rec (motive := fun x => Path Loop.{u} Unit.unit x → Sort v)
            (fun p => motive p) b p),
          Unit.rec (motive := fun x => Path Loop.{u} Unit.unit x → Sort v) (fun p => motive p) c
            (Path.cons p e))
        (fun c => Unit.rec (motive := fun c => ∀ (p : Path Loop.{u} Unit.unit Unit.unit)
            (e : Loop Unit.unit c) (_ : motive p),
            Unit.rec (motive := fun x => Path Loop.{u} Unit.unit x → Sort v) (fun p => motive p) c
              (Path.cons p e))
          (fun p e ih => Unit.rec (motive := fun e => motive (Path.cons p e)) (s p ih) e) c)
        b c p e ih)
    n

theorem Nat.rec'_zero {motive : Nat.{u} → Sort v} (z : motive Nat.zero)
    (s : ∀ n, motive n → motive (Nat.succ n)) : Eq (Nat.rec' z s Nat.zero) z := Eq.refl _
theorem Nat.rec'_succ {motive : Nat.{u} → Sort v} (z : motive Nat.zero)
    (s : ∀ n, motive n → motive (Nat.succ n)) (n : Nat.{u}) :
    Eq (Nat.rec' z s (Nat.succ n)) (s n (Nat.rec' z s n)) := Eq.refl _

/-- The op-image of `Nat` is `Nat` again, by path reversal. -/
noncomputable def Nat.rev : Nat.{u} → Nat.{u} := fun n => (Root.free_op Loop.{u}).to n
theorem Nat.rev_rev (n : Nat.{u}) : Eq (Nat.rev (Nat.rev n)) n := (Root.free_op Loop.{u}).inv_to n
