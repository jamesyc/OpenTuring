module
public import OpenTuring.Machine.Binary
@[expose] public section

namespace OpenTuring.Machine.Binary

variable {Q : Type u} {R : Type v}

/-- Change state labels on both ends of every transition. -/
def Transition.rename (δ : Transition Q) (e : Q ≃ R) : Transition R :=
  fun q b => (δ (e.symm q) b).map fun a => ⟨a.write, a.direction, e a.next⟩

def Configuration.rename (c : Configuration Q) (e : Q ≃ R) : Configuration R :=
  ⟨e c.state, c.tape⟩

theorem step_rename (δ : Transition Q) (e : Q ≃ R) (c : Configuration Q) :
    (step δ c).map (·.rename e) = step (δ.rename e) (c.rename e) := by
  simp only [step, Transition.rename, Configuration.rename, Equiv.symm_apply_apply]
  cases δ c.state c.tape.head <;> rfl

/-- Every successful configuration and the exact time of a halt transfer
through a bijection of the state labels. -/
theorem advance_rename (δ : Transition Q) (e : Q ≃ R) (c : Configuration Q) (n : Nat) :
    (OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step δ) c n).map (·.rename e) = OpenTuring.PartialRun.advance (OpenTuring.Machine.Binary.step (δ.rename e)) (c.rename e) n :=
  OpenTuring.PartialRun.advance_map (·.rename e) (step_rename δ e) c n

end OpenTuring.Machine.Binary
