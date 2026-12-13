module
public import OpenTuring.Arithmetic.StandardReplay
public import OpenTuring.RegisterMachine.Tape.Words
public import OpenTuring.Machine.Tape.Encoding

open OpenTuring.Arithmetic.Machine (clock_nat totalRun totalStep)

open OpenTuring.Encoding.Bits
@[expose] public section

namespace OpenTuring.Arithmetic.Machine

open OpenTuring.Machine.Packed

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {format : RowFormat} {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem encode_cast (q l r : Nat) :
    encode (q : M) (l : M) (r : M) = ((encode (M := Nat) q l r : Nat) : M) := by
  let graph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma pair₃Def.val
  let v : Fin 4 → Nat := ![encode (M := Nat) q l r,q,l,r]
  have standard : graph.val.Evalb v := by
    simp [graph,v,pair₃_defined.iff,encode]
  have lift := sigmaOne_upward_absolute (V := M) graph v standard
  have coords : (Nat.cast ∘ v) = ![((encode (M := Nat) q l r : Nat) : M),(q : M),(l : M),(r : M)] := by
    simp [v,Function.comp_def,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
  rw [coords] at lift
  have meaning : ((encode (M := Nat) q l r : Nat) : M) = encode (q : M) (l : M) (r : M) := by
    simpa [graph,pair₃_defined.iff,encode] using lift
  exact meaning.symm

theorem repeatBit_cast (b : Bool) (n : Nat) (tail : M) :
    repeatBit b (n : M) tail = packWord (List.replicate n b) tail := by
  induction n with
  | zero => simp [packWord]
  | succ n ih =>
    rw [Nat.cast_succ,repeatBit_succ,ih]
    rfl

theorem packWord_bits (word : List Bool) : packWord word (0 : M) = (OpenTuring.Encoding.Bits.bits word : M) := by
  induction word with
  | nil => simp [packWord,OpenTuring.Encoding.Bits.bits]
  | cons b rest ih =>
    change pushBit b (packWord rest 0) = (OpenTuring.Encoding.Bits.bits (b::rest) : M)
    rw [ih]
    cases b <;> simp [OpenTuring.Encoding.Bits.bits,OpenTuring.Encoding.Bits.bit,pushBit,Nat.cast_add,Nat.cast_mul,add_comm]

theorem encodeLiteral_injective : Function.Injective encodeLiteral := by
  rintro ⟨q,l,r⟩ ⟨q',l',r'⟩ eq
  have states := congrArg (fun n : Nat => π₁ n) eq
  have left := congrArg (fun n : Nat => π₁ (π₂ n)) eq
  have right := congrArg (fun n : Nat => π₂ (π₂ n)) eq
  simp only [encodeLiteral,encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair] at states left right
  subst q' l' r'
  rfl

private theorem literalRun_of_totalRun (m : Machine format) (n : Nat) (start stop : Configuration)
    (running : stop.state < m.workingStates) (eq : totalRun m n start = stop) :
    OpenTuring.PartialRun.advance (step m) start n = some stop := by
  induction n generalizing start with
  | zero => exact congrArg some eq
  | succ n ih =>
    cases first : OpenTuring.Machine.Packed.step m start with
    | none =>
      have frozen : ∀ k, totalRun m k start = start := by
        intro k
        induction k with
        | zero => rfl
        | succ k step => rw [totalRun_last,step]; simp [totalStep,first]
      rw [frozen] at eq
      subst stop
      exact ((Nat.not_le_of_gt running) ((step_none_iff m start).mp first)).elim
    | some next =>
      have rest : totalRun m n next = stop := by simpa only [totalRun,totalStep,first,Option.getD_some] using eq
      simpa only [OpenTuring.PartialRun.advance, first, Option.bind_some] using ih next rest

/-- A positive arithmetic clock trace keeps its original time when the
final literal state is active. -/
theorem run_of_clock_eq {m : Machine format} {start stop : Configuration} {n : Nat}
    (same : clock m n (encodeLiteral start) = encodeLiteral stop)
    (active : stop.state < m.workingStates) : OpenTuring.PartialRun.advance (step m) start n = some stop := by
  rw [clock_nat] at same
  exact literalRun_of_totalRun m n start stop active (encodeLiteral_injective same)

theorem reach_of_arithmetic {m : Machine format} {start stop : Configuration}
    (reach : Reaches m (encodeLiteral start) (encodeLiteral stop))
    (active : stop.state < m.workingStates) :
    ∃ n, OpenTuring.PartialRun.advance (step m) start n = some stop := by
  obtain ⟨n,path⟩ := reach
  exact ⟨n, run_of_clock_eq path active⟩

namespace Reference
theorem registers_cast (values : List Nat) (tail : M) :
    registers (values.map Nat.cast) tail = packWord (OpenTuring.Machine.Tape.Encoding.registers values) tail := by
  induction values with
  | nil => rfl
  | cons v values ih =>
    change pushBit false (repeatBit true ((v : M)+1) (registers (values.map Nat.cast) tail)) = _
    rw [← Nat.cast_succ,repeatBit_cast,ih]
    simp only [OpenTuring.Machine.Tape.Encoding.registers,List.flatMap_cons,packWord_append]
    rfl

theorem encode_atRight (q : Nat) (l r : List Bool) :
    encodeLiteral (OpenTuring.Machine.Tape.Encoding.atRight q l r) =
      cell q (packWord l (0 : Nat)) (packWord r 0) := by
  simp only [OpenTuring.Machine.Tape.Encoding.atRight,encodeLiteral,cell,packWord_bits,Arithmetic.natCast_nat]

theorem encode_atLeft (q : Nat) (l r : List Bool) :
    encodeLiteral (OpenTuring.Machine.Tape.Encoding.atLeft q l r) =
      fromLeft q (packWord l (0 : Nat)) (packWord r 0) := by
  cases l with
  | nil =>
    rw [OpenTuring.Machine.Tape.Encoding.atLeft,List.tail_nil,List.headD_nil,encode_atRight,packWord_nil,packWord_cons]
    rw [← pushBit_false_zero (M := Nat),fromLeft_pushBit,pushBit_false_zero]
    rfl
  | cons b l =>
    rw [OpenTuring.Machine.Tape.Encoding.atLeft,List.tail_cons,List.headD_cons,encode_atRight,packWord_cons,packWord_cons,
      fromLeft_pushBit]
    rfl

theorem pack_replicate (bit : Bool) (n : Nat) (l : List Bool) (tail : Nat) :
    packWord (List.replicate n bit ++ l) tail = repeatBit bit n (packWord l tail) := by
  rw [packWord_append,← repeatBit_cast]
  simp only [Arithmetic.natCast_nat]

theorem pack_registers (values : List Nat) (l : List Bool) (tail : Nat) :
    packWord (OpenTuring.Machine.Tape.Encoding.registers values ++ l) tail = registers values (packWord l tail) := by
  rw [packWord_append]
  have castId : @Nat.cast Nat (Arithmetic.natCast Nat) = id := funext Arithmetic.natCast_nat
  simpa only [castId,List.map_id] using
    (registers_cast (M := Nat) values (packWord l tail)).symm

theorem pack_replicate_nil (bit : Bool) (n : Nat) (tail : Nat) :
    packWord (List.replicate n bit) tail = repeatBit bit n tail := by
  simpa only [List.append_nil,packWord_nil] using pack_replicate bit n [] tail

theorem pack_registers_nil (values : List Nat) (tail : Nat) :
    packWord (OpenTuring.Machine.Tape.Encoding.registers values) tail = registers values tail := by
  simpa only [List.append_nil,packWord_nil] using pack_registers values [] tail

end Reference
end OpenTuring.Arithmetic.Machine
