module

public import NFCS149.ModelPhysicalStartup
public import NFCS149.ModelSourceDefinability

/-! Exact internal calibration from the literal machine to its source loop.
The source loop includes every command, MODE, emission, and refill. Its coded
iteration and the physical halting history may both have nonstandard length.
-/

@[expose] public section
namespace NFCS149

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.ModelMacros

variable {A : Type} [L_arith.Structure A]

/-- First ordinary source epoch: empty cache, bottom marker3, and word2.
The packed bottom marker is the numeral6. -/
noncomputable def initialSource : A :=
  ModelSource.code (ofNatA A 1) (zeroA A) (zeroA A) (zeroA A) (ofNatA A 6) (ofNatA A 2)

theorem native_initialSource (hPA : A ⊨ PA) :
    ModelSource.native (initialSource (A := A)) =
      ArithRMState.ofNat A ⟨RegisterMacros.label 8, PhysicalStartup.epochStore⟩ := by
  rw [initialSource, ModelSource.native_ready hPA]
  simp only [ArithRMState.ofNat]
  congr 1
  funext register
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))) register

/-- In every PA model, literal machine halting is equivalent to an internally
coded source iteration which reaches the actual incoming-cache alarm. -/
theorem internal_halts_iff_source (hPA : A ⊨ PA) :
    (A ⊨ sigma1Halts machine) ↔
      IterationHalts (ModelSource.next hPA) ModelSource.alarm (initialSource (A := A)) := by
  rw [ModelPhysicalStartup.internal_halts_iff_epoch hPA, ← native_initialSource hPA]
  exact ModelSource.halts_iff hPA initialSource

end NFCS149
