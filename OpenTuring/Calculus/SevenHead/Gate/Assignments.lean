module
public import OpenTuring.Calculus.SevenHead.Codes.HeadEvaluation
@[expose] public section
namespace OpenTuring.Calculus.SevenHead.Codes
universe u
variable {α : Type u}

theorem evalCode_erase_self_under_two (n i j : Nat) (hni : n ≠ i) (hnj : n ≠ j)
    (mem : α → α → Prop) (s : Assignment α) (c x y : α) :
    evalCode mem n (OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set s n c) i x) j y) ↔
      evalCode mem n (OpenTuring.Store.set (OpenTuring.Store.set s i x) j y) := by
  rw [OpenTuring.Store.set_comm s (a := n) (b := i) hni c x,
    OpenTuring.Store.set_comm (OpenTuring.Store.set s i x) (a := n) (b := j) hnj c y]
  exact evalCode_self_independent n mem (OpenTuring.Store.set (OpenTuring.Store.set s i x) j y) c

end OpenTuring.Calculus.SevenHead.Codes
