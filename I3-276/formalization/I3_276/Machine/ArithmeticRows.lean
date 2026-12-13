module
public import I3_276.Machine.Bindings
@[expose] public section

open I3_276.Shared

namespace I3_276

attribute [local irreducible] literal packedLiteral

def sourceRow (q : Fin 276) (read : Bool) : Nat :=
  literal[2*q.val+read.toNat]?.getD 0

def sourceWrites (q : Fin 276) (read : Bool) : Bool := sourceRow q read / 2 % 2 == 1

def sourceMovesRight (q : Fin 276) (read : Bool) : Bool := sourceRow q read % 2 == 1

def sourceTarget (q : Fin 276) (read : Bool) : Nat := sourceRow q read / 4

theorem sourceWrites_eq (q : Fin 276) (read : Bool) :
    sourceWrites q read = (Nat.mod (Nat.div (sourceRow q read) 2) 2 == 1) := rfl

theorem sourceTarget_eq (q : Fin 276) (read : Bool) :
    sourceTarget q read = Nat.div (sourceRow q read) 4 := rfl

theorem sourceRow_index (q : Fin 276) (read : Bool) :
    2*q.val+read.toNat < literal.size := by
  have hq := q.isLt
  have hb : read.toNat < 2 := by cases read <;> decide
  rw [literal_binding.2.1]
  omega

theorem sourceRow_lookup (q : Fin 276) (read : Bool) :
    machine.rowCode q read = sourceRow q read := by
  let i := 2*q.val+read.toNat
  have iBound : i < literal.size := sourceRow_index q read
  have listBound : i < literal.toList.zipIdx.length :=
    (List.length_zipIdx.trans Array.length_toList).symm ▸ iBound
  have rowIn : (literal[i],i) ∈ literal.toList.zipIdx := by
    have hit := List.getElem_mem (l := literal.toList.zipIdx) (n := i) (h := listBound)
    simpa only [List.getElem_zipIdx,Array.getElem_toList,Nat.zero_add] using hit
  have source := List.all_eq_true.mp literal_binding.2.2.1 _ rowIn
  simp only [beq_iff_eq] at source
  simpa only [OpenTuring.Machine.Packed.Machine.rowCode, sourceRow,
    ← show i = 2*q.val+read.toNat from rfl,Array.getElem?_eq_getElem iBound,
    Option.getD_some] using source

theorem sourceRow_target (q : Fin 276) (read : Bool) : sourceRow q read / 4 ≤ 276 := by
  let i := 2*q.val+read.toNat
  have iBound : i < literal.size := sourceRow_index q read
  have li : i < literal.toList.length := Array.length_toList.symm ▸ iBound
  have member : literal[i] ∈ literal.toList := by
    simpa only [Array.getElem_toList] using List.getElem_mem (l := literal.toList) (n := i) (h := li)
  have h := List.all_eq_true.mp literal_binding.2.2.2.1 _ member
  simpa only [sourceRow,← show i = 2*q.val+read.toNat from rfl,Array.getElem?_eq_getElem iBound,
    Option.getD_some,decide_eq_true_eq] using h

end I3_276
