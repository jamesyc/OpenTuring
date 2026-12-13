module
public import OpenTuring.SetTheory.Coding.ElementaryOrdinals
public import OpenTuring.FirstOrder.MembershipFragment

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStage

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem successorFormula successorFormula_eval)
open OpenTuring.FirstOrder.MembershipFragment (rename rename_eval)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

local notation "Point" => Domain (fun (x y : V) => x ∈ y)

private def emptyFormula : Formula 1 := .universal ((.mem 0 1 : Formula 2).negation)

private theorem reads_empty {D : V} (transitive : IsTransitive D) (x : Point D) :
    emptyFormula.eval (domainMem D) ![x] ↔ x.val = ∅ := by
  simp only [emptyFormula, Formula.eval_universal, Formula.eval_negation, Formula.eval]
  change (∀ q : Point D, q.val ∉ x.val) ↔ x.val = ∅
  constructor
  · intro missing
    exact isEmpty_iff_eq_empty.mp (fun q h => missing ⟨q, transitive.transitive x.val x.property q h⟩ h)
  · intro eq
    simp [eq]

private def inductiveFormula : Formula 1 :=
  (.ex ((rename emptyFormula ![0]).conjunction (.mem 0 1)) : Formula 1).conjunction
    (.universal (.imp (.mem 0 1) (.ex ((rename successorFormula ![0, 1]).conjunction (.mem 0 2)))))

private theorem reads_inductive {D : V} (transitive : IsTransitive D) (x : Point D) :
    inductiveFormula.eval (domainMem D) ![x] ↔ IsInductive x.val := by
  have atEmpty (e : Point D) :
      (rename emptyFormula (![0] : Fin 1 → Fin 2)).eval (domainMem D) (Fin.cases e ![x]) ↔ e.val = ∅ := by
    rw [rename_eval]
    exact reads_empty transitive e
  have atStep (n s : Point D) :
      (rename successorFormula (![0, 1] : Fin 2 → Fin 3)).eval (domainMem D) (Fin.cases s (Fin.cases n ![x])) ↔
        s.val = SetTheory.succ n.val := by
    rw [rename_eval]
    have args : Fin.cases s (Fin.cases n ![x]) ∘ (![0, 1] : Fin 2 → Fin 3) = ![s, n] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => have eq : i = 0 := Subsingleton.elim _ _; subst i; rfl
    rw [args]
    exact successorFormula_eval transitive s n
  simp only [inductiveFormula, Formula.eval_conjunction, Formula.eval_universal, Formula.eval, atEmpty, atStep]
  change ((∃ e : Point D, e.val = ∅ ∧ e.val ∈ x.val) ∧
      ∀ n : Point D, n.val ∈ x.val → ∃ s : Point D, s.val = SetTheory.succ n.val ∧ s.val ∈ x.val) ↔ _
  constructor
  · rintro ⟨⟨e, equal, inside⟩, successor⟩
    refine ⟨(equal ▸ inside), fun n hn => ?_⟩
    obtain ⟨s, eq, next⟩ := successor ⟨n, transitive.transitive x.val x.property n hn⟩ hn
    exact eq ▸ next
  · intro closed
    have zero : (∅ : V) ∈ x.val := closed.1
    refine ⟨⟨⟨∅, transitive.transitive x.val x.property _ zero⟩, rfl, zero⟩, fun n hn => ?_⟩
    have next : SetTheory.succ n.val ∈ x.val := closed.2 n.val hn
    exact ⟨⟨SetTheory.succ n.val, transitive.transitive x.val x.property _ next⟩, rfl, next⟩

private def omegaFormula : Formula 1 := inductiveFormula.conjunction
  (.universal (.imp (rename inductiveFormula ![0]) (.universal (.imp (.mem 0 2) (.mem 0 1)))))

private theorem reads_omega {D : V} (transitive : IsTransitive D) (omegaIn : (ω : V) ∈ D) (x : Point D) :
    omegaFormula.eval (domainMem D) ![x] ↔ x.val = (ω : V) := by
  have readsInductive (y : Point D) :
      (rename inductiveFormula (![0] : Fin 1 → Fin 2)).eval (domainMem D) (Fin.cases y ![x]) ↔ IsInductive y.val := by
    rw [rename_eval]
    exact reads_inductive transitive y
  simp only [omegaFormula, Formula.eval_conjunction, Formula.eval_universal]
  rw [reads_inductive transitive x]
  simp only [Formula.eval_universal, Formula.eval, readsInductive]
  change (IsInductive x.val ∧ (∀ y : Point D, IsInductive y.val → ∀ t : Point D, t.val ∈ x.val → t.val ∈ y.val)) ↔ _
  constructor
  · rintro ⟨existsOmega, least⟩
    exact subset_antisymm (fun t ht => least ⟨ω, omegaIn⟩ ω_isInductive ⟨t, transitive.transitive _ x.property t ht⟩ ht)
      existsOmega.ω_subset
  · intro eq
    refine ⟨eq.symm ▸ ω_isInductive, fun y yInductive t ht => ?_⟩
    exact yInductive.ω_subset _ (eq ▸ ht)

/-- An elementary self-map of a transitive domain containing the
model's ω fixes the entire set ω, including in nonstandard models. -/
theorem elementary_fixes_omega {D : V} (transitive : IsTransitive D) (omegaIn : (ω : V) ∈ D)
    {j : Point D → Point D} (elementary : Elementary (domainMem D) j) : j ⟨ω, omegaIn⟩ = ⟨ω, omegaIn⟩ := by
  let n : Point D := ⟨ω, omegaIn⟩
  have values : j ∘ (![n] : Fin 1 → Point D) = ![j n] := by
    funext i
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h := (elementary omegaFormula ![n]).mp ((reads_omega transitive omegaIn n).mpr rfl)
  rw [values] at h
  exact Subtype.ext ((reads_omega transitive omegaIn (j n)).mp h)

end OpenTuring.SetTheory.RankStage
