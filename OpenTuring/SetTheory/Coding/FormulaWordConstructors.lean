module
public import OpenTuring.SetTheory.Coding.FormulaWordPrefix

/-! Append expression nodes to a formula word. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.Coding.FormulaWords
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

structure FormulaNodeAt (word index arity : V) : Prop where
  formed : IsFormulaWord word
  indexMem : index ∈ lh word
  arityEq : nodeArity word index = arity

theorem FormulaNodeAt.append_mem {word n x y : V} (old : IsFormulaWord word)
    (nNat : n ∈ (ω : V)) (hx : x ∈ n) (hy : y ∈ n) :
    FormulaNodeAt (word ⁀' nodeRecord n 0 x y) (lh word) n ∧
      ∀ {d args}, Tuple d args n →
        (Satisfies d (word ⁀' nodeRecord n 0 x y) (lh word) args ↔ znth args x ∈ znth args y) := by
  have fields := nodeRecord_fields (read_appended_node word (nodeRecord n 0 x y) old.1)
  have formed : IsFormulaNode (word ⁀' nodeRecord n 0 x y) (lh word) := by
    unfold IsFormulaNode
    rw [fields.1, fields.2.1, fields.2.2.1, fields.2.2.2]
    exact ⟨nNat, .inl ⟨rfl, hx, hy⟩⟩
  have good := old.append formed
  have here := appended_index (record := nodeRecord n 0 x y) old.1
  refine ⟨⟨good, here, fields.1⟩, fun tuple => ?_⟩
  apply Satisfies.leaf good here (fields.1.symm ▸ tuple)
  intro table
  rw [NodeSatisfies.atomic_mem fields.2.1, fields.2.2.1, fields.2.2.2]

theorem FormulaNodeAt.append_imp {word n x y : V}
    (left : FormulaNodeAt word x n) (right : FormulaNodeAt word y n) :
    FormulaNodeAt (word ⁀' nodeRecord n 3 x y) (lh word) n ∧
      ∀ {d args}, Tuple d args n →
        (Satisfies d (word ⁀' nodeRecord n 3 x y) (lh word) args ↔
          (Satisfies d word x args → Satisfies d word y args)) := by
  have old := left.formed
  have nNat : n ∈ (ω : V) := left.arityEq ▸ (old.2.2 x left.indexMem).1
  let record := nodeRecord n 3 x y
  have fields := nodeRecord_fields (read_appended_node word record old.1)
  have prefixProof := FormulaPrefix.append word record old.1
  have leftArity := (prefixProof.fields left.indexMem).1.trans left.arityEq
  have rightArity := (prefixProof.fields right.indexMem).1.trans right.arityEq
  have formed : IsFormulaNode (word ⁀' record) (lh word) := by
    unfold IsFormulaNode
    rw [fields.1, fields.2.1, fields.2.2.1, fields.2.2.2]
    exact ⟨nNat, .inr (.inr (.inr (.inl ⟨rfl, left.indexMem, right.indexMem, leftArity, rightArity⟩)))⟩
  have good := old.append formed
  have here := appended_index (record := record) old.1
  refine ⟨⟨good, here, fields.1⟩, fun tuple => ?_⟩
  have op := Satisfies.implication good here (fields.1.symm ▸ tuple) fields.2.1
  rw [fields.2.2.1, fields.2.2.2] at op
  exact op.trans ((prefixProof.satisfaction old good left.indexMem).symm.imp
    (prefixProof.satisfaction old good right.indexMem).symm)

theorem FormulaNodeAt.append_ex {word n x : V}
    (nNat : n ∈ (ω : V)) (body : FormulaNodeAt word x (succ n)) :
    FormulaNodeAt (word ⁀' nodeRecord n 4 x 0) (lh word) n ∧
      ∀ {d args}, Tuple d args n →
        (Satisfies d (word ⁀' nodeRecord n 4 x 0) (lh word) args ↔
          ∃ value ∈ d, Satisfies d word x (args ⁀' value)) := by
  have old := body.formed
  let record := nodeRecord n 4 x 0
  have fields := nodeRecord_fields (read_appended_node word record old.1)
  have prefixProof := FormulaPrefix.append word record old.1
  have bodyArity := (prefixProof.fields body.indexMem).1.trans body.arityEq
  have formed : IsFormulaNode (word ⁀' record) (lh word) := by
    unfold IsFormulaNode
    rw [fields.1, fields.2.1, fields.2.2.1]
    exact ⟨nNat, .inr (.inr (.inr (.inr (.inl ⟨rfl, body.indexMem, bodyArity⟩))))⟩
  have good := old.append formed
  have here := appended_index (record := record) old.1
  refine ⟨⟨good, here, fields.1⟩, fun tuple => ?_⟩
  have op := Satisfies.existential good here (fields.1.symm ▸ tuple) fields.2.1
  rw [fields.2.2.1] at op
  exact op.trans (exists_congr fun _ => and_congr_right fun _ =>
    (prefixProof.satisfaction old good body.indexMem).symm)

theorem node_transfer {a b i n : V} (front : FormulaPrefix a b) (formed : IsFormulaWord b)
    (node : FormulaNodeAt a i n) : FormulaNodeAt b i n :=
  ⟨formed,front.length i node.indexMem,(front.fields node.indexMem).1.trans node.arityEq⟩

theorem append_bot {word n : V} (wf : IsFormulaWord word) (nNat : n ∈ (ω : V)) :
    FormulaNodeAt (word ⁀' nodeRecord n 2 0 0) (lh word) n ∧
      ∀ {d args}, Tuple d args n → ¬Satisfies d (word ⁀' nodeRecord n 2 0 0) (lh word) args := by
  have fields := nodeRecord_fields (read_appended_node word (nodeRecord n 2 0 0) wf.1)
  have formed : IsFormulaNode (word ⁀' nodeRecord n 2 0 0) (lh word) := by
    unfold IsFormulaNode
    rw [fields.1,fields.2.1]
    exact ⟨nNat,.inr (.inr (.inl rfl))⟩
  have good := wf.append formed
  have inside := appended_index (record := nodeRecord n 2 0 0) wf.1
  refine ⟨⟨good,inside,fields.1⟩,fun tuple => ?_⟩
  exact (Satisfies.leaf good inside (fields.1.symm ▸ tuple) (fun _ => NodeSatisfies.falsity fields.2.1)).mp

theorem conjunction {word li ri n : V} (left : FormulaNodeAt word li n) (right : FormulaNodeAt word ri n) :
    ∃ joined index, FormulaPrefix word joined ∧ FormulaNodeAt joined index n ∧
      ∀ d args, Tuple d args n →
        (Satisfies d joined index args ↔ Satisfies d word li args ∧ Satisfies d word ri args) := by
  have nNat : n ∈ (ω : V) := left.arityEq ▸ (left.formed.2.2 li left.indexMem).1
  obtain ⟨bottom,bottomTruth⟩ := append_bot left.formed nNat
  let f₁ := FormulaPrefix.append word (nodeRecord n 2 0 0) left.formed.1
  obtain ⟨notRight,notRightTruth⟩ := FormulaNodeAt.append_imp (node_transfer f₁ bottom.formed right) bottom
  let f₂ := FormulaPrefix.append _ (nodeRecord n 3 ri (lh word)) bottom.formed.1
  obtain ⟨implies,impliesTruth⟩ := FormulaNodeAt.append_imp (node_transfer (f₁.trans f₂) notRight.formed left) notRight
  let f₃ := FormulaPrefix.append _ (nodeRecord n 3 li (lh (word ⁀' nodeRecord n 2 0 0))) notRight.formed.1
  obtain ⟨out,outTruth⟩ := FormulaNodeAt.append_imp implies (node_transfer (f₂.trans f₃) implies.formed bottom)
  let f₄ := FormulaPrefix.append _ (nodeRecord n 3 (lh ((word ⁀' nodeRecord n 2 0 0) ⁀' nodeRecord n 3 ri (lh word))) (lh word)) implies.formed.1
  refine ⟨_,_,((f₁.trans f₂).trans f₃).trans f₄,out,?_⟩
  intro d args tuple
  have b : Satisfies d _ _ args ↔ False := iff_false_intro (bottomTruth tuple)
  have q : Satisfies d _ _ args ↔ ¬Satisfies d word ri args :=
    (notRightTruth tuple).trans ((f₁.satisfaction right.formed bottom.formed right.indexMem).symm.imp b)
  have pq : Satisfies d _ _ args ↔ (Satisfies d word li args → ¬Satisfies d word ri args) :=
    (impliesTruth tuple).trans (((f₁.trans f₂).satisfaction left.formed notRight.formed left.indexMem).symm.imp q)
  have final := (outTruth tuple).trans (pq.imp
    (((f₂.trans f₃).satisfaction bottom.formed implies.formed bottom.indexMem).symm.trans b))
  classical
  refine final.trans ⟨?_,?_⟩
  · intro h
    exact ⟨by_contradiction fun hp => h (fun p => (hp p).elim),
      by_contradiction fun hq => h (fun _ => hq)⟩
  · rintro ⟨hp,hq⟩ h
    exact h hp hq

end OpenTuring.SetTheory.Coding.FormulaWords
