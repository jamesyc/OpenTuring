module

public import OpenTuring.Arithmetic.Interpretation.CodedRelational

@[expose] public section

/-! Well-formedness of coded relational formulas from locally valid atom handlers. -/

namespace OpenTuring.Arithmetic.Interpretation.CodedRelational

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Source Target : Language} [Source.Encodable] [Source.LORDefinable]
variable [Target.Encodable] [Target.LORDefinable]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Term graphs are well-formed when the supplied function handler preserves scope on valid
argument vectors and well-formed argument graphs. -/
theorem termConstruction_valid (equality : Semisentence Target 3)
    (func : (Fin 2 → V) → V → V → V → V → V) (funcDef : 𝚺ᴬ₁.Semisentence 7)
    (hFunc : 𝚺ᴬ₁.DefinedFunction (fun v : Fin 6 → V =>
      func (v ·.succ.succ.succ.succ) (v 0) (v 1) (v 2) (v 3)) funcDef)
    (funcValid : ∀ {ε n k symbol args graphs : V}, IsSemiterm Target n ε →
      Source.IsFunc k symbol → IsSemitermVec Source k n args → len graphs = k →
      (∀ i < k, IsSemiformula Target (n + 1) graphs.[i]) →
      IsSemiformula Target (n + 1) (func ![n, ε] k symbol args graphs))
    {ε n : V} (marker : IsSemiterm Target n ε) :
    ∀ t, IsSemiterm Source n t →
      IsSemiformula Target (n + 1) (termGraph Source (termConstruction equality func funcDef hFunc) ε n t) := by
  let kernel := termConstruction equality func funcDef hFunc
  let : 𝚺ᴬ₁-Function₃ (termGraph Source kernel) := (termGraph_defined kernel).to_definable
  refine IsSemiterm.induction 𝚷
    (P := fun t => IsSemiformula Target (n + 1) (termGraph Source kernel ε n t)) ?_ ?_ ?_ ?_
  · definability
  · intro z hz
    unfold termGraph
    rw [kernel.result_bvar (L := Source)]
    exact equality_valid equality marker.termBShift (by simp) (by simp [hz])
  · intro x
    unfold termGraph
    rw [kernel.result_fvar (L := Source)]
    exact equality_valid equality marker.termBShift (by simp) (by simp)
  · intro k symbol args hSymbol hArgs ih
    unfold termGraph
    rw [kernel.result_func' hSymbol hArgs.isUTerm]
    apply funcValid marker hSymbol hArgs (by simp [hArgs.isUTerm])
    intro i hi
    rw [kernel.nth_resultVec Source ![n, ε] hArgs.isUTerm hi]
    exact ih i hi

private theorem guard_valid (domain : Semisentence Target 2) {ε n : V}
    (marker : IsSemiterm Target n ε) :
    IsSemiformula Target (n + 1) (un (Target := Target) (tq domain) (bs (Target := Target) ε) ^#0) := by
  have hd : IsSemiformula Target 2 (tq domain : V) := by
    rw [tq_eq]
    simpa only [Nat.cast_ofNat] using (Sentence.quote_isSemiformula (V := V) domain)
  exact hd.subst (m := n + 1) (by
    rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two]]
    simp [bs, marker.termBShift])

/-- A certified atom handler must produce a formula in the current scope on valid arguments.
The formula kernel then preserves well-formedness through every connective and binder. -/
theorem formulaConstruction_valid (domain : Semisentence Target 2)
    (atom : V → V → V → V → V) (atomDef : 𝚺ᴬ₁.Semisentence 5)
    (hAtom : 𝚺ᴬ₁-Function₄ atom via atomDef)
    (atomValid : ∀ {ε n k r args : V}, IsSemiterm Target n ε → Source.IsRel k r →
      IsSemitermVec Source k n args → IsSemiformula Target n (atom ⟪n, ε⟫ k r args)) :
    ∀ {n p : V}, IsSemiformula Source n p →
      ∀ {ε : V}, IsSemiterm Target n ε →
        IsSemiformula Target n (translate Source (formulaConstruction domain atom atomDef hAtom) ε n p) := by
  let kernel := formulaConstruction domain atom atomDef hAtom
  let : 𝚺ᴬ₁-Function₃ (translate Source kernel) := (translate_defined kernel).to_definable
  apply IsSemiformula.induction1 𝚷 (L := Source)
    (P := fun n p => ∀ ε, IsSemiterm Target n ε →
      IsSemiformula Target n (translate Source kernel ε n p))
  · definability
  · intro n k r args hr hargs ε he
    unfold translate
    rw [kernel.result_rel (L := Source) hr hargs.isUTerm]
    exact atomValid he hr hargs
  · intro n k r args hr hargs ε he
    unfold translate
    rw [kernel.result_nrel (L := Source) hr hargs.isUTerm]
    change IsSemiformula Target n (neg Target _)
    exact IsSemiformula.neg_iff.mpr (atomValid he hr hargs)
  · intro n ε _
    unfold translate
    rw [kernel.result_verum (L := Source)]
    change IsSemiformula Target n ^⊤
    simp
  · intro n ε _
    unfold translate
    rw [kernel.result_falsum (L := Source)]
    change IsSemiformula Target n ^⊥
    simp
  · intro n p q hp hq ihp ihq ε he
    unfold translate
    rw [kernel.result_and (L := Source) hp.isUFormula hq.isUFormula]
    exact IsSemiformula.and.mpr ⟨ihp ε he, ihq ε he⟩
  · intro n p q hp hq ihp ihq ε he
    unfold translate
    rw [kernel.result_or (L := Source) hp.isUFormula hq.isUFormula]
    exact IsSemiformula.or.mpr ⟨ihp ε he, ihq ε he⟩
  · intro n p hp ih ε he
    have hShift : IsSemiterm Target (n + 1) (bs (Target := Target) ε) := he.termBShift
    unfold translate
    rw [kernel.result_all (L := Source) hp.isUFormula rfl]
    simpa [kernel, formulaConstruction, IsSemiformula.neg_iff, translate] using
      And.intro (guard_valid domain he) (ih _ hShift)
  · intro n p hp ih ε he
    have hShift : IsSemiterm Target (n + 1) (bs (Target := Target) ε) := he.termBShift
    unfold translate
    rw [kernel.result_exs (L := Source) hp.isUFormula rfl]
    simpa [kernel, formulaConstruction, translate] using
      And.intro (guard_valid domain he) (ih _ hShift)

/-- The arity-indexed public formula wrapper for a kernel with locally valid atoms. -/
noncomputable def translateFormula (domain : Semisentence Target 2)
    (atom : V → V → V → V → V) (atomDef : 𝚺ᴬ₁.Semisentence 5)
    (hAtom : 𝚺ᴬ₁-Function₄ atom via atomDef)
    (atomValid : ∀ {ε n k r args : V}, IsSemiterm Target n ε → Source.IsRel k r →
      IsSemitermVec Source k n args → IsSemiformula Target n (atom ⟪n, ε⟫ k r args))
    {n : ℕ} (marker : Bootstrapping.Semiterm V Target n)
    (formula : Bootstrapping.Semiformula V Source n) : Bootstrapping.Semiformula V Target n :=
  translateTyped Source (formulaConstruction domain atom atomDef hAtom)
    (fun e p => formulaConstruction_valid domain atom atomDef hAtom atomValid p.isSemiformula e.isSemiterm)
    marker formula

end OpenTuring.Arithmetic.Interpretation.CodedRelational
