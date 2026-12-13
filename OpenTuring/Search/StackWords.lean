module
public import OpenTuring.Encoding.Pairing.ModelDecode

@[expose] public section
namespace OpenTuring.Search.StackWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
noncomputable section

/-- Commands are prepended to an arbitrary unread continuation. -/
def skipWord (p : V) := cantor 0 p
theorem pushed {w : V} (nz : w ≠ 0) (x : V) : cantor x w ≠ 0 := by
  intro e
  rw [← cantor_zero (V := V)] at e
  exact nz (cantor_injective e).2

theorem nonzero_top {x : V} (nz : x ≠ 0) (w : V) : cantor x w ≠ 0 := by
  intro e
  rw [← cantor_zero (V := V)] at e
  exact nz (cantor_injective e).1

def shifts : Nat → V → V
  | 0, p => p
  | n+1, p => skipWord (shifts n p)

def stack (xs : List V) (w : V) := xs.foldr cantor w

theorem stack_ne (xs : List V) {w : V} (nz : w ≠ 0) : stack xs w ≠ 0 := by
  induction xs with
  | nil => exact nz
  | cons x xs ih => exact pushed ih x

/-- H observes the full stack, accumulator, unread cursor and depth.
A skip may halt immediately. It suffices that halting after the pop
implies halting before it. -/
def CanSkip (H : V → V → V → V → Prop) : Prop :=
  ∀ w t p d h, w ≠ 0 → H w h p d → H (cantor h w) t (skipWord p) d

variable {H : V → V → V → V → Prop}

theorem select (skip : CanSkip H) (xs : List V) (w t p d h : V) (nz : w ≠ 0) :
    ∃ u, H (cantor h w) u p d →
      H (stack xs (cantor h w)) t (shifts xs.length p) d := by
  induction xs generalizing t with
  | nil => exact ⟨t,id⟩
  | cons x xs ih =>
    obtain ⟨u,r⟩ := ih x
    exact ⟨u,fun s => skip _ _ _ _ _ (stack_ne xs (pushed nz h)) (r s)⟩

theorem take_top (skip : CanSkip H) (xs : List V) (w t p d h : V) (nz : w ≠ 0) :
    H w h p d → H (stack xs (cantor h w)) t (shifts xs.length (skipWord p)) d := by
  obtain ⟨u,r⟩ := select skip xs w t (skipWord p) d h nz
  exact fun s => r (skip _ _ _ _ _ nz s)

/-- The prefix may depend on the continuation, never on the saved
stack. F observes a clean dispatch at stack w, result t and cursor p. -/
def Produces (F : V → V → V → Prop) (x : V) : Prop :=
  ∀ p, ∃ q, ∀ w, w ≠ 0 → F w x p → F w 0 q

variable {F : V → V → V → Prop}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem Produces.zero : Produces F 0 := fun p => ⟨p,fun _ _ => id⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem Produces.map {x y : V} (pr : Produces F x)
    (step : ∀ p, ∃ q, ∀ w, w ≠ 0 → F w y p → F w x q) : Produces F y := by
  intro p
  obtain ⟨q,s⟩ := step p
  obtain ⟨r,f⟩ := pr q
  exact ⟨r,fun w nz h => f w nz (s w nz h)⟩

/-- Save a sentinel and the first result before running the second
compiler. The client supplies the local two-operand instruction. -/
theorem Produces.combine {x y z : V} (fst : Produces F x) (snd : Produces F y)
    (save : V → V) (store : ∀ w t p, w ≠ 0 → F (cantor t w) 0 p → F w t (save p))
    (applyPair : ∀ p, ∃ q, ∀ w, w ≠ 0 → F w z p → F (cantor x (cantor 0 w)) y q) :
    Produces F z := by
  intro p
  obtain ⟨q,r⟩ := applyPair p
  obtain ⟨second,s⟩ := snd q
  obtain ⟨first,f⟩ := fst (save second)
  refine ⟨save first,fun w nz h => ?_⟩
  have base := pushed nz 0
  exact store _ _ _ nz (f _ base (store _ _ _ base (s _ (pushed base x) (r w nz h))))

end

end OpenTuring.Search.StackWords
