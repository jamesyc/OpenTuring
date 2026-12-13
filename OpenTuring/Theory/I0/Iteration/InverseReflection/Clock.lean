module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLimit
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingTheta

public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem finite_history_choice : ∀ n ∈ (ω : V), HistoryChoice n := by
  have defP : ℒₛₑₜ-predicate[V] HistoryChoice := by
    apply Defined.to_definable (φ := OrdinalChoice.formula)
    refine .mk fun v => ?_
    have eq : v = ![v 0] := by funext i; exact Fin.cases rfl (fun j => j.elim0) i
    exact (Iff.of_eq (congrArg (fun w => OrdinalChoice.formula.Evalb w) eq)).trans (formula_eval (v 0))
  apply naturalNumber_induction HistoryChoice defP
  · intro Y r _ _
    exact ⟨∅,by simp [zero_def,mem_function_iff],fun i hi => (not_mem_empty (show i ∈ (∅ : V) from hi)).elim⟩
  · intro n hn prior Y r pop total
    obtain ⟨f,fn,ok⟩ := prior Y r pop (fun i hi => total i (mem_succ_iff.mpr (.inr hi)))
    obtain ⟨a,ha,allowed⟩ := total n (mem_succ_self n) f fn
    letI := IsFunction.of_mem fn
    have sf : Seq f := ⟨inferInstance,n,domain_eq_of_mem_function fn,IsOrdinal.nat hn⟩
    have len : lh f = n := sf.lh_eq_of (domain_eq_of_mem_function fn)
    let g := f ⁀' a
    have inRange : range g ⊆ Y := by
      intro y hy
      obtain ⟨i,hit⟩ := mem_range_iff.mp hy
      rcases kpair_mem_seqCons_iff.mp hit with ⟨_,rfl⟩ | old
      · exact ha
      · exact (mem_of_mem_functions fn old).2
    have length : lh g = SetTheory.succ n := (Seq.lh_seqCons a sf).trans (congrArg SetTheory.succ len)
    have gf : g ∈ Y ^ SetTheory.succ n := length ▸ seq_function_into (sf.seqCons a) inRange
    have cut (k : V) (below : k ⊆ n) : g ↾ k = f ↾ k := by
      apply mem_ext_iff.mpr
      intro p
      constructor
      · intro hp
        obtain ⟨e,i,hi,y,rfl⟩ := mem_restrict_iff.mp hp
        exact kpair_mem_restrict_iff.mpr ⟨(Seq.mem_seqCons_iff_of_lt (len.symm ▸ below i hi)).mp e,hi⟩
      · intro hp
        obtain ⟨e,i,hi,y,rfl⟩ := mem_restrict_iff.mp hp
        exact kpair_mem_restrict_iff.mpr ⟨Seq.subset_seqCons f a _ e,hi⟩
    refine ⟨g,gf,fun i hi y edge => ?_⟩
    rcases mem_succ_iff.mp hi with eq | before
    · subst i
      have hit := (at_iff_mem_kpair _ _ _).mp edge
      have atN : (⟨lh f,y⟩ₖ : V) ∈ g := len.symm ▸ hit
      have same := (lh_mem_seqCons_iff sf).mp atN
      rw [cut n (subset_refl _),IsFunction.restrict_eq_self f n (by rw [domain_eq_of_mem_function fn]),same]
      exact allowed
    · have inside : i ∈ lh f := len.symm ▸ before
      have e := (Seq.mem_seqCons_iff_of_lt inside).mp ((at_iff_mem_kpair _ _ _).mp edge)
      rw [cut i ((IsOrdinal.nat hn).toIsTransitive.transitive i before)]
      exact ok i before y ((at_iff_mem_kpair _ _ _).mpr e)

/-- Pointed dependent choice suffices for full history-dependent choice
of internal length ω. This permits the countable bound at Θ without
assuming the target long choice principle. -/
theorem omega_history_choice (dc : OpenTuring.SetTheory.Choice.PointedDC V) : OrdinalChoice.HistoryChoice (ω : V) := by
  apply history_choice_of_cofinal (Ordinal.ω (V := V)) id (DefinableFunction.projection 0) dc
    (fun _ hn => IsOrdinal.nat hn) (fun i hi => IsTransitive.ω.transitive i hi)
    (fun i _ z hz => mem_succ_iff.mpr (.inr hz)) _ (fun n hn => finite_history_choice n hn)
  exact fun i hi => ⟨SetTheory.succ i,ω_succ_closed hi,mem_succ_self i⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
