module
public import I3_276.Calibration.ModelRegisterFrame
public import I3_276.Search.Simulation
public import I3_276.Calibration.LexicalLayout
public import I3_276.Search.Semantics
open OpenTuring (Store)

@[expose] public section

open I3_276.Shared

open OpenTuring

namespace I3_276.Search.ModelStep
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open VM

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def storeRegs (u : M) (r : Nat) : M := Store.ofCode u (reg (role r))

/-- The program counter is standard. The register contents and the elapsed
time witnessing reachability belong to the arithmetic model. -/
def At (i : Nat) (u : M) : Prop :=
  i < Decoder.count ∧ VM.Model.At (Decoder.addr i) (storeRegs u)

theorem at_definable (i : Nat) : 𝚺ᴬ₁-Predicate (At (M := M) i) := by
  change 𝚺ᴬ₁-Predicate (fun u : M => i < Decoder.count ∧ VM.Model.At (Decoder.addr i) (fun r => Store.ofCode u (reg (role r))))
  by_cases h : i < Decoder.count
  · simpa only [h,true_and] using
      VM.Model.at_definable (M := M) (Decoder.addr i) (fun r => reg (role r))
  · simp [h]

theorem scheduler : At sourceCode.entry (Store.code (fun _ : (Fin 12) => (0 : M))) := by
  refine ⟨by decide, ?_⟩
  change VM.Model.At (Decoder.addr 0) (fun i => Store.ofCode (Store.code _) (reg (role i)))
  rw [Decoder.addr_zero,Store.ofCode_code]
  exact VM.Model.scheduler

private theorem runJumps (sound : DecoderCorrect) {i j} (walk : JumpPath i j) (s : Nat → M)
    (start : VM.Model.At (Decoder.addr i) s) : VM.Model.At (Decoder.addr j) s := by
  induction walk with
  | refl => exact start
  | step bound row _ ih =>
    have step := (sound _ bound).1
    have command := Option.some.inj row
    change Decoder.cmd _ = _ at command
    rw [command] at step
    exact ih (VM.Model.jump step s start)

private theorem finish (sound : DecoderCorrect) {j} (bound : j < Decoder.count) (u : M)
    (arrived : VM.Model.At (Decoder.addr j) (storeRegs u)) : At (nextPC j) u :=
  ⟨nextPC_lt j bound,runJumps sound (pcJumps j bound) _ arrived⟩

private theorem role_small (i : Nat) : role i < 12 := by
  by_cases b : i < 11
  · exact (by decide +kernel : ∀ x : Fin 11, role x.val < 12) ⟨i,b⟩
  · have h : ¬ i < (#[0,10,6,2,5,8,3,7,1,4,9] : Array Nat).size := b
    unfold role
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    decide

private theorem reg_inj {t : Nat} (small : t < 11) (i : Nat) :
    reg (role i) = reg (role t) ↔ i = t := by
  rw [← role_inj small i]
  simp [reg,Fin.ext_iff,Nat.mod_eq_of_lt (role_small i),Nat.mod_eq_of_lt (role_small t)]

private theorem write_eq (u v : M) (r : Nat) (small : r < 11) :
    VM.Model.setReg (storeRegs u) r v = storeRegs (Store.writeCode (reg (role r)) u v) := by
  funext i
  simp [storeRegs,Store.writeCode,Store.set,VM.Model.setReg,OpenTuring.Store.set,reg_inj small i]

/-- One source row, interpreted over a store coded inside the model. -/
private def Effect (op : OpenTuring.RegisterMachine.Instruction Nat Nat) (u : M) : Prop :=
  match op with
  | .inc r n => At n (Store.writeCode (reg r) u (Store.ofCode u (reg r) + 1))
  | .decNZ r z n =>
    (Store.ofCode u (reg r) = 0 → At z u) ∧
    (Store.ofCode u (reg r) ≠ 0 → At n (Store.writeCode (reg r) u (Store.ofCode u (reg r) - 1)))
  | .jmp n => At n u
  | .halt => (haltsDef machine).val.Evalb (![] : Fin 0 → M)

private theorem effect_of_row (sound : DecoderCorrect) {i op} {u : M}
    (row : sourceCode.row i = some op) (start : At i u) : Effect op u := by
  obtain ⟨bound,atCell⟩ := start
  obtain ⟨checked,valid⟩ := sound i bound
  have targets := Decoder.targets_valid i
  change some (encoded (Decoder.cmd i)) = some op at row
  obtain rfl := Option.some.inj row
  cases h : Decoder.cmd i with
  | inc r n =>
    rw [h] at checked valid targets
    apply finish sound targets
    rw [← write_eq _ _ r valid.1]
    exact VM.Model.inc _ _ r valid.1 valid.2 checked _ atCell
  | decNZ r z n =>
    rw [h] at checked valid targets
    constructor
    · intro zero
      exact finish sound targets.1 _ (VM.Model.dec_zero _ _ _ r valid.1 checked _ zero atCell)
    · intro nonzero
      apply finish sound targets.2
      rw [← write_eq _ _ r valid.1]
      exact VM.Model.dec_pos _ _ _ r valid.1 valid.2 checked _ nonzero atCell
  | jmp n =>
    rw [h] at checked targets
    exact finish sound targets _ (VM.Model.jump checked _ atCell)
  | halt =>
    rw [h] at checked
    exact VM.Model.stop checked _ atCell

theorem codeMachine (sound : DecoderCorrect) :
    Lexical.CodeMachine sourceCode (At (M := M)) ((haltsDef machine).val.Evalb (![] : Fin 0 → M)) := by
  have cast (r : (Fin 12)) : reg r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  refine ⟨at_definable, ?_, ?_, ?_, ?_⟩
  · intro i j r u row start
    simpa only [Effect, cast r] using effect_of_row sound row start
  · intro i j z r u row zero start
    simpa only [Effect, cast r] using (effect_of_row sound row start).1
      (by simpa only [cast r] using zero)
  · intro i j z r u row nonzero start
    simpa only [Effect, cast r] using (effect_of_row sound row start).2
      (by simpa only [cast r] using nonzero)
  · intro i u row start
    exact effect_of_row sound row start

end I3_276.Search.ModelStep
