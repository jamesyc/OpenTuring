module
public import OpenTuring.SetTheory.Classes.PairMerge
public import OpenTuring.SetTheory.Classes.TupleSplit
public import OpenTuring.SetTheory.Classes.TypeBasis

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords

/-! Native, internally finite arity induction. The induction predicate is
an actual first-order definable predicate of the model. -/
namespace OpenTuring.SetTheory.Classes.ArityPromotion
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Classes.FiniteGame

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def PreservesAt (d g n : V) : Prop :=
  ∀ word, IsFormulaWord word → ∀ index ∈ lh word, nodeArity word index = n →
    ∀ args, Tuple d args n → ∀ images, ReadsTuple g args images →
      (Satisfies d word index args ↔ Satisfies d word index images)

theorem preservesAt_defined (d g : V) : ℒₛₑₜ-predicate (PreservesAt d g) := by
  letI := formulaWord_defines (V := V) |>.to_definable
  letI := nodeArity_defined (V := V)
  letI := tuple_defines (V := V) |>.to_definable
  letI := (readsTuple_defines (V := V)).to_definable
  letI := satisfies_defines (V := V) |>.to_definable
  unfold PreservesAt
  definability

theorem all_arities {d g : V} (member : g ∈ d ^ d)
    (f : {x : V // x ∈ d} → {x : V // x ∈ d})
    (graph : ∀ x y, ⟨x.val,y.val⟩ₖ ∈ g ↔ y = f x)
    (binary : BinaryAgreement (fun x y => x.val ∈ y.val) f)
    (C : PairCoding (fun x y : {x : V // x ∈ d} => x.val ∈ y.val))
    (unary : PreservesAt d g (succ (0 : V))) : PreservesSatisfaction d d g := by
  have every : ∀ n ∈ (ω : V), PreservesAt d g n := by
    apply naturalNumber_induction (PreservesAt d g) (preservesAt_defined d g)
    · intro word wf index inside arity args tuple images read
      have a : args = 0 := tuple.1.isempty_of_lh_eq_zero tuple.2.1
      have b : images = 0 := read.sequence.isempty_of_lh_eq_zero (read.length.trans tuple.2.1)
      rw [a,b]
    · intro n nNat ih
      rcases (cases_mem_succ_nat nNat).2 n (mem_succ_self n) with zero|⟨k,kn,rfl⟩
      · exact zero.symm ▸ unary
      · have kNat : k ∈ (ω : V) := IsTransitive.ω.transitive _ nNat _ kn
        intro word wf index inside arity args tuple images read
        have imageTuple : Tuple d images (succ (succ k)) :=
          TypeBasis.ReadsTuple.imageTuple member tuple read
        obtain ⟨s,st,x,xd,rfl⟩ := TupleSplit.split tuple (ω_succ_closed kNat)
        obtain ⟨u,ut,y,yd,rfl⟩ := TupleSplit.split st kNat
        obtain ⟨t,tt,X,Xd,rfl⟩ := TupleSplit.split imageTuple (ω_succ_closed kNat)
        obtain ⟨v,vt,Y,Yd,rfl⟩ := TupleSplit.split tt kNat
        obtain ⟨before,atX⟩ := TupleSplit.unappend st.1 tt.1 (tt.2.1.trans st.2.1.symm) read
        obtain ⟨baseRead,atY⟩ := TupleSplit.unappend ut.1 vt.1 (vt.2.1.trans ut.2.1.symm) before
        let x₀ : {z : V // z ∈ d} := ⟨x,xd⟩
        let y₀ : {z : V // z ∈ d} := ⟨y,yd⟩
        let x₁ : {z : V // z ∈ d} := ⟨X,Xd⟩
        let y₁ : {z : V // z ∈ d} := ⟨Y,Yd⟩
        have eqX : x₁ = f x₀ := (graph x₀ x₁).mp atX
        have eqY : y₁ = f y₀ := (graph y₀ y₁).mp atY
        have codeAt : ⟨(C.pair x₀ y₀).val,(C.pair x₁ y₁).val⟩ₖ ∈ g :=
          (graph _ _).mpr ((congrArg₂ C.pair eqX eqY).trans (C.map_pair binary x₀ y₀).symm)
        obtain ⟨merged,root,node,truth⟩ := PairMerge.merge C kNat ⟨wf,inside,arity⟩
        have shorter := ih merged node.formed root node.indexMem node.arityEq
          (u ⁀' (C.pair x₀ y₀).val) (ut.append (C.pair x₀ y₀).property)
          (v ⁀' (C.pair x₁ y₁).val) (TupleSplit.reads_append baseRead ut.1 codeAt)
        exact (truth u ut x₀ y₀).symm.trans (shorter.trans (truth v vt x₁ y₁))
  intro word wf index inside args tuple images read
  exact every (nodeArity word index) (wf.2.2 index inside).1 word wf index inside rfl args tuple images read

end OpenTuring.SetTheory.Classes.ArityPromotion
