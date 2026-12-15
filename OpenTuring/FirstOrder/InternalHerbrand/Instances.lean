module
public import OpenTuring.FirstOrder.InternalHerbrand.Rewriting
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-! # Internally finite certificates for existential instances

Each certificate is a coded finite set of formulas. A member is either the
specified quantifier-free conclusion or an existential formula whose typed
instance is another member. There is no external list-length bound: witnesses,
formula codes, and certificate sets all belong to the arithmetic model.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

variable (L) in
/-- Every formula in the finite certificate either finishes the instance or
has a typed existential-instantiation successor in the same certificate. -/
def InstanceClosed (conclusion nodes : V) : Prop :=
  ∀ p ∈ nodes, IsFormula L p ∧
    (p = conclusion ∨ ∃ body term, p = ^∃ body ∧ IsSemiformula L 1 body ∧
      IsTerm L term ∧ substs1 L term body ∈ nodes)

variable (L) in
/-- A quantifier-free instance obtained by successive actual coded
existential instantiations. -/
def Instance (source conclusion : V) : Prop :=
  IsFormula L conclusion ∧ IsQuantifierFree L conclusion ∧
    ∃ nodes, source ∈ nodes ∧ InstanceClosed L conclusion nodes

theorem instanceClosed_defined : ℒₒᵣ-relation (InstanceClosed (V := V) L) := by
  unfold InstanceClosed
  definability

theorem instance_defined : ℒₒᵣ-relation (Instance (V := V) L) := by
  let := instanceClosed_defined (V := V) (L := L)
  let := quantifierFree_defined (V := V) (L := L)
  unfold Instance
  definability

namespace InstanceClosed

theorem mono {q nodes larger : V} (h : InstanceClosed L q nodes)
    (sub : nodes ⊆ larger) : ∀ p ∈ nodes, IsFormula L p ∧
      (p = q ∨ ∃ body term, p = ^∃ body ∧ IsSemiformula L 1 body ∧
        IsTerm L term ∧ substs1 L term body ∈ larger) := by
  intro p mem
  obtain ⟨formed,leaf | ⟨body,term,eq,bodyFormed,termFormed,next⟩⟩ := h p mem
  · exact ⟨formed,Or.inl leaf⟩
  · exact ⟨formed,Or.inr ⟨body,term,eq,bodyFormed,termFormed,sub next⟩⟩

theorem prepend {q nodes body term : V} (h : InstanceClosed L q nodes)
    (bodyFormed : IsSemiformula L 1 body) (termFormed : IsTerm L term)
    (next : substs1 L term body ∈ nodes) :
    InstanceClosed L q (insert (^∃ body) nodes) := by
  intro p member
  rcases mem_bitInsert_iff.mp member with rfl | member
  · exact ⟨by simpa using bodyFormed,
      Or.inr ⟨body,term,rfl,bodyFormed,termFormed,mem_bitInsert_iff.mpr (Or.inr next)⟩⟩
  · exact h.mono (fun _ hx => mem_bitInsert_iff.mpr (Or.inr hx)) p member

theorem shift {q nodes : V} (h : InstanceClosed L q nodes) :
    InstanceClosed L (shift L q) (setShift L nodes) := by
  intro p member
  obtain ⟨original,mem,rfl⟩ := mem_setShift_iff.mp member
  obtain ⟨formed,leaf | ⟨body,term,rfl,bodyFormed,termFormed,next⟩⟩ := h original mem
  · exact ⟨formed.shift,Or.inl (congrArg (Bootstrapping.shift L) leaf)⟩
  · refine ⟨formed.shift,Or.inr ⟨Bootstrapping.shift L body,termShift L term,
      shift_exs bodyFormed.isUFormula,bodyFormed.shift,termFormed.termShift,?_⟩⟩
    have commutes : Bootstrapping.shift L (substs1 L term body) =
        substs1 L (termShift L term) (Bootstrapping.shift L body) := by
      simpa [substs1,termFormed.isUTerm] using
        shift_substs bodyFormed (IsSemitermVec.singleton.mpr termFormed)
    rw [← commutes]
    exact shift_mem_setShift next

end InstanceClosed

namespace Instance

theorem conclusion_formed {p q : V} (h : Instance L p q) : IsFormula L q := h.1

theorem conclusion_quantifierFree {p q : V} (h : Instance L p q) :
    IsQuantifierFree L q := h.2.1

theorem source_formed {p q : V} (h : Instance L p q) : IsFormula L p := by
  obtain ⟨_,_,nodes,mem,closed⟩ := h
  exact (closed p mem).1

theorem refl {p : V} (formed : IsFormula L p) (shape : IsQuantifierFree L p) :
    Instance L p p := by
  refine ⟨formed,shape,insert p (∅ : V),by simp,?_⟩
  intro q mem
  have : q = p := by simpa using mem
  subst q
  exact ⟨formed,Or.inl rfl⟩

theorem prepend {p term q : V} (formed : IsSemiformula L 1 p) (typed : IsTerm L term)
    (h : Instance L (substs1 L term p) q) : Instance L (^∃ p) q := by
  obtain ⟨qFormed,qShape,nodes,mem,closed⟩ := h
  exact ⟨qFormed,qShape,insert (^∃ p) nodes,by simp,closed.prepend formed typed mem⟩

/-- Unfold a certificate without replacing internal numbers by external ones. -/
theorem cases {p q : V} (h : Instance L p q) :
    p = q ∨ ∃ body term, p = ^∃ body ∧ IsSemiformula L 1 body ∧
      IsTerm L term ∧ Instance L (substs1 L term body) q := by
  obtain ⟨qFormed,qShape,nodes,mem,closed⟩ := h
  rcases (closed p mem).2 with leaf | ⟨body,term,eq,bodyFormed,typed,next⟩
  · exact Or.inl leaf
  · exact Or.inr ⟨body,term,eq,bodyFormed,typed,qFormed,qShape,nodes,next,closed⟩

theorem eq_of_quantifierFree {p q : V} (h : Instance L p q)
    (shape : IsQuantifierFree L p) : p = q := by
  rcases h.cases with eq | ⟨body,term,rfl,formed,_,_⟩
  · exact eq
  · change prefixShape L (^∃ body) = 0 at shape
    rw [prefixShape_exs formed.isUFormula] at shape
    exact (existentialShape_ne_zero _ shape).elim

theorem shift {p q : V} (h : Instance L p q) :
    Instance L (shift L p) (shift L q) := by
  obtain ⟨formed,shape,nodes,mem,closed⟩ := h
  exact ⟨formed.shift,(quantifierFree_shift formed.isUFormula).mpr shape,
    setShift L nodes,shift_mem_setShift mem,closed.shift⟩

end Instance
end OpenTuring.FirstOrder.InternalHerbrand
