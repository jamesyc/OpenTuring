module
public import OpenTuring.SetTheory.Classes.TruthInsert
public import OpenTuring.SetTheory.Coding.FormulaWordConstructors
public import OpenTuring.SetTheory.Classes.PairCoding

@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

/-! Compile a fixed finite formula into an existing internal word. Its
free slots and ambient arity may be arbitrary naturals of the model. -/
namespace OpenTuring.SetTheory.Classes.FiniteCompiler
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Classes.FiniteGame
open SequenceInsert

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def boundedEval (d : V) : {n : Nat} → Formula n → (Fin n → V) → Prop
  | _,.mem i j,v => v i ∈ v j
  | _,.bot,_ => False
  | _,.imp p q,v => boundedEval d p v → boundedEval d q v
  | _,.ex p,v => ∃ x ∈ d, boundedEval d p (Fin.cases x v)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem boundedEval_typed (d : V) {n : Nat} (p : Formula n) (v : Fin n → {x : V // x ∈ d}) :
    boundedEval d p (fun i => (v i).val) ↔ p.eval (fun x y => x.val ∈ y.val) v := by
  induction p with
  | mem | bot => rfl
  | imp p q hp hq => exact (hp v).imp (hq v)
  | ex p ih =>
    have values (x : {x : V // x ∈ d}) : (fun i => (Fin.cases (motive := fun _ => {x : V // x ∈ d}) x v i).val) =
        Fin.cases x.val (fun i => (v i).val) := by
      funext i
      cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨x,xd,holds⟩
      have h := ih (Fin.cases ⟨x,xd⟩ v)
      rw [values] at h
      exact ⟨⟨x,xd⟩,h.mp holds⟩
    · rintro ⟨x,holds⟩
      have h := ih (Fin.cases x v)
      rw [values] at h
      exact ⟨x.val,x.property,h.mpr holds⟩

theorem compile {n : Nat} (p : Formula n) (word arity : V) (slots : Fin n → V)
    (wf : IsFormulaWord word) (nNat : arity ∈ (ω : V)) (bound : ∀ i, slots i ∈ arity) :
    ∃ translated index, FormulaPrefix word translated ∧ FormulaNodeAt translated index arity ∧
      ∀ d args, Tuple d args arity →
        (Satisfies d translated index args ↔ boundedEval d p (fun i => znth args (slots i))) := by
  induction p generalizing word arity with
  | mem i j =>
    obtain ⟨node,semantics⟩ := FormulaNodeAt.append_mem wf nNat (bound i) (bound j)
    exact ⟨_,_,FormulaPrefix.append _ _ wf.1,node,fun _ _ h => semantics h⟩
  | bot =>
    obtain ⟨node,semantics⟩ := append_bot wf nNat
    exact ⟨_,_,FormulaPrefix.append _ _ wf.1,node,fun _ _ h => iff_false_intro (semantics h)⟩
  | imp p q hp hq =>
    obtain ⟨left,li,leftPrefix,leftNode,leftTruth⟩ := hp word arity slots wf nNat bound
    obtain ⟨right,ri,rightPrefix,rightNode,rightTruth⟩ := hq left arity slots leftNode.formed nNat bound
    have leftThere := node_transfer rightPrefix rightNode.formed leftNode
    obtain ⟨node,semantics⟩ := FormulaNodeAt.append_imp leftThere rightNode
    refine ⟨_,_,(leftPrefix.trans rightPrefix).trans (FormulaPrefix.append _ _ rightNode.formed.1),node,?_⟩
    intro d args tuple
    refine (semantics tuple).trans ?_
    exact (((rightPrefix.satisfaction leftNode.formed rightNode.formed leftNode.indexMem).symm.trans
      (leftTruth d args tuple)).imp (rightTruth d args tuple))
  | ex p ih =>
    let bodySlots : Fin (_ + 1) → V := Fin.cases arity slots
    have bodyBound : ∀ i, bodySlots i ∈ succ arity := by
      intro i
      cases i using Fin.cases
      · exact mem_succ_self _
      · exact mem_succ_iff.mpr (.inr (bound _))
    obtain ⟨body,bi,front,node,truth⟩ := ih word (succ arity) bodySlots wf (ω_succ_closed nNat) bodyBound
    obtain ⟨out,semantics⟩ := FormulaNodeAt.append_ex nNat node
    refine ⟨_,_,front.trans (FormulaPrefix.append _ _ node.formed.1),out,?_⟩
    intro d args tuple
    refine (semantics tuple).trans (exists_congr fun x => and_congr_right fun xd => ?_)
    have env : (fun i => znth (args ⁀' x) (bodySlots i)) = Fin.cases x (fun i => znth args (slots i)) := by
      funext i
      cases i using Fin.cases with
      | zero =>
        change znth (args ⁀' x) arity = x
        rw [←tuple.2.1]
        exact append_last tuple.1 x
      | succ i => exact append_read tuple.1 (tuple.2.1.symm ▸ bound i) x
    exact (truth d (args ⁀' x) (tuple.append xd)).trans (by rw [env])

end OpenTuring.SetTheory.Classes.FiniteCompiler
