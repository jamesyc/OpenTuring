module
public import OpenTuring.SetTheory.Rank.FoundationSyntax
public import OpenTuring.SetTheory.Rank.OrdinalCases

/-! Zero and limit ordinals satisfy the internal even-ordinal formula. -/
public section

namespace OpenTuring.SetTheory.Rank
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A successor-closed ordinal has even finite tail zero. -/
theorem SuccClosed.even (γ : Ordinal V) (closed : SuccClosed γ) :
    evenOrdinalDef.Evalb ![(γ : V)] := by
  have empty : Defined (fun x : Fin 1 → V => x 0 = ∅) isEmpty := by
    refine .mk fun x => ?_
    simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := x 0))
  simp [evenOrdinalDef, Semiformula.eval_nestFormulae, Semiformula.eval_nestFormulaeFunc, IsOrdinal.defined.iff,
      ω.defined.iff, empty.iff, seq.defined.iff, lh.defined.iff, succ.defined.iff, znth.defined.iff,
      Semiterm.val_bvar,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, Matrix.vecForall_iff, Matrix.vec_single_eq_const,
      Function.comp_def, Fin.forall_fin_succ, eq_comm]
  let chain : V := !⟦(γ : V)⟧
  have seq : Seq chain := singleton_seq _
  have value : znth chain (∅ : V) = (γ : V) :=
    seq.znth_eq_of_mem ((mem_singleton_seq_iff _ _).mpr rfl)
  refine ⟨γ.ordinal, ∅, empty_mem_ω, chain, seq, ?_, value.symm, ?_, ?_,
    fun i hi => (not_mem_empty hi).elim⟩
  · simp [chain]
  · rw [value]
    exact γ.ordinal
  · rw [value]
    intro a ha
    exact ⟨(IsOrdinal.of_mem ha).toOrdinal.succ, closed _ ha, mem_succ_self a⟩

end OpenTuring.SetTheory.Rank
