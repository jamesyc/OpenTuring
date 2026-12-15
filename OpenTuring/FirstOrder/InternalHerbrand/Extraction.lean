module
public import OpenTuring.FirstOrder.InternalHerbrand.Results

/-! # Internal Herbrand extraction for existential-prefix sequents

The input is an actual Foundation derivation with no cut nodes. Induction is
on its internally coded proof, using full first-order PA induction. The output
is an internally finite quantifier-free expansion, with explicit instance
certificates and another actual cut-free proof. No external standardness
assumption is made about the input proof or the output expansion.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open InternalProof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

set_option maxHeartbeats 800000 in
theorem extract {d : V} (proof : CutFree (∅ : Theory L) d)
    (shape : PrefixSequent L (fstIdx d)) : Expanded L (fstIdx d) := by
  have predicate : ℒₒᵣ-predicate (fun d : V => CutFree (∅ : Theory L) d →
      PrefixSequent L (fstIdx d) → Expanded L (fstIdx d)) := by
    let := ranked_defined (V := V) (T := (∅ : Theory L))
    let := prefixSequent_defined (V := V) (L := L)
    let := expanded_defined (V := V) (L := L)
    definability
  refine OpenTuring.ArithmeticModel.order_induction predicate (fun d ih proof shape => ?_) d proof shape
  rcases Restricted.rule proof with ⟨valid,
    (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hp⟩ | ⟨s,p,q,dp,dq,rfl,hp,hdp,hdq⟩ |
    ⟨s,p,q,d,rfl,hp,hd⟩ | ⟨s,p,d,rfl,hp,hd⟩ | ⟨s,p,t,d,rfl,hp,ht,hd⟩ |
    ⟨s,d,rfl,sub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,p,rfl,hp,mem⟩)⟩
  · simp only [fstIdx_axL] at valid shape ⊢
    exact Expanded.identity (valid p hp)
      (prefix_and_neg_quantifierFree (valid p hp).isUFormula (shape p hp) (shape _ hn)) hp hn
  · simp only [fstIdx_verumIntro] at shape ⊢
    exact Expanded.verum hp
  · simp only [fstIdx_andIntro] at valid shape ⊢
    have formed : IsFormula L p ∧ IsFormula L q := by simpa using valid _ hp
    have shapes := (prefix_and formed.1.isUFormula formed.2.isUFormula).mp (shape _ hp)
    have leftShape : PrefixSequent L (fstIdx dp) := by
      rw [hdp.1]
      exact shape.insert shapes.1.existential
    have rightShape : PrefixSequent L (fstIdx dq) := by
      rw [hdq.1]
      exact shape.insert shapes.2.existential
    apply Expanded.conjunction (valid _ hp) shapes.1 shapes.2 hp
    · simpa only [hdp.1] using ih dp (by simp) hdp.2 leftShape
    · simpa only [hdq.1] using ih dq (by simp) hdq.2 rightShape
  · simp only [fstIdx_orIntro] at valid shape ⊢
    have formed : IsFormula L p ∧ IsFormula L q := by simpa using valid _ hp
    have shapes := (prefix_or formed.1.isUFormula formed.2.isUFormula).mp (shape _ hp)
    have childShape : PrefixSequent L (fstIdx d) := by
      rw [hd.1]
      exact (shape.insert shapes.2.existential).insert shapes.1.existential
    apply Expanded.disjunction (valid _ hp) shapes.1 shapes.2 hp
    simpa only [hd.1] using ih d (by simp) hd.2 childShape
  · simp only [fstIdx_allIntro] at valid shape ⊢
    have formed : IsSemiformula L 1 p := by simpa using valid _ hp
    exact (not_prefix_all formed.isUFormula (shape _ hp)).elim
  · simp only [fstIdx_exsIntro] at valid shape ⊢
    have formed : IsSemiformula L 1 p := by simpa using valid _ hp
    have bodyShape := (prefix_exs formed.isUFormula).mp (shape _ hp)
    have instanceShape := (existentialPrefix_substs1 formed ht).mpr bodyShape
    have childShape : PrefixSequent L (fstIdx d) := by
      rw [hd.1]
      exact shape.insert instanceShape
    apply Expanded.existential formed ht hp
    simpa only [hd.1] using ih d (by simp) hd.2 childShape
  · simp only [fstIdx_wkRule] at shape ⊢
    exact (ih d (by simp) hd (shape.mono sub)).weaken sub
  · simp only [fstIdx_shiftRule] at shape ⊢
    have childShape : PrefixSequent L (fstIdx d) :=
      PrefixSequent.of_shift (Ranked.derivation hd).isFormulaSet (by rwa [← eq])
    rw [eq]
    exact (ih d (by simp) hd childShape).shift
  · exact (Ranked.no_cut proof).elim
  · have impossible : False := by
      change V ⊧/![p] (⊥ : Semisentence ℒₒᵣ 1) at mem
      simpa using mem
    exact impossible.elim

/-- Public sequent-level form, retaining the actual cut-free proof and all
finite instantiation certificates in the result. -/
theorem extract_sequent {s : V} (proof : DerivableBelow (∅ : Theory L) 0 s)
    (shape : PrefixSequent L s) : Expanded L s := by
  obtain ⟨d,rfl,proof⟩ := proof
  exact extract proof shape

end OpenTuring.FirstOrder.InternalHerbrand
