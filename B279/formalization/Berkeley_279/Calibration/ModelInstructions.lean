module
public import Berkeley_279.Calibration.ModelFrameDefinability
public import Berkeley_279.Machine.Decoder
@[expose] public section

namespace Berkeley_279.Native.Model

open OpenTuring.RegisterMachine OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def registers (rs : Fin 9 → M) : Nat → M :=
  fun i => if h : i < 9 then rs ⟨i,h⟩ else 0

theorem registers_read (rs : Fin 9 → M) (r : Fin 9) : registers rs r.val = rs r := by
  simp only [registers,r.isLt,↓reduceDIte]

theorem registers_write (rs : Fin 9 → M) (r : Fin 9) (v : M) :
    registers (OpenTuring.Store.set rs r v) = setReg (registers rs) r.val v := by
  funext i
  by_cases h : i < 9
  · simp only [registers,h,↓reduceDIte,OpenTuring.Store.set,setReg,Fin.ext_iff]
  · have different : i ≠ r.val := by have := r.isLt; omega
    simp only [registers,h,↓reduceDIte,setReg,OpenTuring.Store.set,different,↓reduceIte]

def AtSite (pc : Fin Decoder.graph.size) (rs : Fin 9 → M) : Prop :=
  At (Decoder.addr pc.val) (registers rs)

/-- Uniform instruction semantics, including nonstandard register values. -/
def InstructionWorks (pc : Fin Decoder.graph.size) :
    OpenTuring.RegisterMachine.Instruction (Fin 9) (Fin Decoder.graph.size) → Prop
  | .inc r dst => ∀ rs : Fin 9 → M,
      AtSite pc rs → AtSite dst (OpenTuring.Store.set rs r (rs r + 1))
  | .decNZ r zero positive => ∀ rs : Fin 9 → M,
      (rs r = 0 → AtSite pc rs → AtSite zero rs) ∧
      (rs r ≠ 0 → AtSite pc rs → AtSite positive (OpenTuring.Store.set rs r (rs r - 1)))
  | .jmp dst => ∀ rs : Fin 9 → M, AtSite pc rs → AtSite dst rs
  | .halt => ∀ rs : Fin 9 → M, AtSite pc rs →
      (haltsDef Berkeley_279.Machine.mirrorMachine).val.Evalb (![] : Fin 0 → M)

theorem instruction_works (pc : Fin Decoder.graph.size)
    (instr : OpenTuring.RegisterMachine.Instruction (Fin 9) (Fin Decoder.graph.size))
    (checked : verifySite (Decoder.addr pc.val)
      (instr.map Fin.val (fun q => Decoder.addr q.val)) = true) :
    InstructionWorks (M := M) pc instr := by
  have valid := valid_of_verifySite checked
  cases instr with
  | inc r dst =>
    intro rs reached
    unfold AtSite
    rw [registers_write]
    simpa only [registers_read] using
      inc _ _ r.val r.isLt valid.2 checked (registers rs) reached
  | decNZ r zero positive =>
    intro rs
    constructor
    · intro empty reached
      exact dec_zero _ _ _ r.val r.isLt checked (registers rs)
        (by simpa only [registers_read] using empty) reached
    · intro nonempty reached
      unfold AtSite
      rw [registers_write]
      simpa only [registers_read] using
        dec_pos _ _ _ r.val r.isLt valid.2 checked (registers rs)
          (by simpa only [registers_read] using nonempty) reached
  | jmp dst => exact fun rs reached => jump checked (registers rs) reached
  | halt => exact fun rs reached => stop checked (registers rs) reached

theorem decoder_instruction_works
    (verified : ∀ i, i < Decoder.count →
      verifySite (Decoder.addr i) (Decoder.decode (Decoder.cmd i)) = true)
    (pc : Fin Decoder.graph.size) :
    InstructionWorks (M := M) pc (Decoder.finiteCommand pc) := by
  apply instruction_works
  have checked := verified pc.val (by simpa only [Decoder.graph_size] using pc.isLt)
  have same : Decoder.decode (Decoder.cmd pc.val) =
      (Decoder.finiteCommand pc).map Fin.val (fun q => Decoder.addr q.val) := by
    simp only [Decoder.cmd,pc.isLt,↓reduceDIte]
    cases Decoder.finiteCommand pc <;> rfl
  rwa [same] at checked

end Berkeley_279.Native.Model
