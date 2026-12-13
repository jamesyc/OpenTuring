module
public import OpenTuring.RegisterMachine.Basic
public import OpenTuring.Store.Placement

@[expose] public section
namespace OpenTuring.RegisterMachine.Blocks.Eight
abbrev Reg := Fin 8

structure Bank (V : Type) where
  w : V
  b : V
  t : V
  p : V
  a : V
  d : V
  h : V
  f : V

inductive Role
  | stack | scratch | top | pending | parameter | depth | hypothesis | work
  deriving DecidableEq

def roleAt (r : Reg) : Role := (match r.val with
    | 0 => .stack | 1 => .scratch | 2 => .top | 3 => .pending
    | 4 => .parameter | 5 => .depth | 6 => .hypothesis | _ => .work)

def placement : Store.Placement Role Reg where
  encode
    | .stack => 0
    | .scratch => 1
    | .top => 2
    | .pending => 3
    | .parameter => 4
    | .depth => 5
    | .hypothesis => 6
    | .work => 7
  decode r := some (roleAt r)
  decode_encode role := by cases role <;> rfl
  encode_decode := by
    intro r role
    revert r
    simp only [Reg, Fin.forall_fin_succ, Fin.forall_fin_zero]
    repeat' first | constructor | (intro h; cases h; rfl)

def Bank.read {V : Type} (s : Bank V) : Role → V
  | .stack => s.w | .scratch => s.b | .top => s.t | .pending => s.p
  | .parameter => s.a | .depth => s.d | .hypothesis => s.h | .work => s.f

def Bank.get {V : Type} (s : Bank V) (i : Reg) : V :=
  s.read (roleAt i)

theorem Bank.get_encode {V : Type} (s : Bank V) (role : Role) :
    s.get (placement.encode role) = s.read role := by cases role <;> rfl

def Bank.put {V : Type} (s : Bank V) (i : Reg) (n : V) : Bank V :=
  match i.val with
  | 0 => {s with w := n} | 1 => {s with b := n} | 2 => {s with t := n}
  | 3 => {s with p := n} | 4 => {s with a := n} | 5 => {s with d := n}
  | 6 => {s with h := n} | _ => {s with f := n}

theorem Bank.put_get {V : Type} (s : Bank V) (i : Reg) (n : V) :
    (s.put i n).get = Store.set s.get i n := by
  funext j
  have h : ∀ i j : Reg, (s.put i n).get j = Store.set s.get i n j := by
    simp only [Reg, Fin.forall_fin_succ, Fin.forall_fin_zero]
    repeat' first | constructor | rfl | trivial
  exact h i j

abbrev clean {V : Type} [Zero V] (w t p a d h : V) : Bank V := ⟨w,0,t,p,a,d,h,0⟩

/-- A view of a register triple with arbitrary fixed background registers. -/
structure Triple {V : Type} (f : V → V → V → Bank V) (r s t : Reg) : Prop where
  get1 : ∀ x y z, (f x y z).get r = x
  get2 : ∀ x y z, (f x y z).get s = y
  get3 : ∀ x y z, (f x y z).get t = z
  put1 : ∀ x y z v, (f x y z).put r v = f v y z
  put2 : ∀ x y z v, (f x y z).put s v = f x v z
  put3 : ∀ x y z v, (f x y z).put t v = f x y v

end OpenTuring.RegisterMachine.Blocks.Eight
