module
public import OpenTuring.Calculus.RelationEquations.Guarded.Dictionary.Derivation
public import OpenTuring.Calculus.RelationEquations.Guarded.Ground
public import OpenTuring.Calculus.RelationEquations.Guarded.RelationLaws
@[expose] public section

open OpenTuring.Rewriting

namespace OpenTuring.Calculus.RelationEquations.Guarded.Dictionary

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Equational OpenTuring.Calculus.RelationEquations.Guarded.Templates

/-- A dictionary may correlate the fourth capture with the first three.
The ordinary and guarded projections must cover their separate domains. -/
structure Coverage {Word : Type u} (fields : Word → Fin 4 → RawTerm) : Prop where
  ordinary : ∀ a b c, ∃ w, fields w 0 = a ∧ fields w 1 = b ∧ fields w 2 = c
  guarded : ∀ d, Guarded d → ∃ w, fields w 3 = d
  safe : ∀ w, Guarded (fields w 3)

/-- Transport coverage along a guard-preserving involution of raw terms. -/
theorem Coverage.map_involutive {Word : Type u} {fields : Word → Fin 4 → RawTerm}
    (cover : Coverage fields) (change : RawTerm → RawTerm) (involutive : ∀ t, change (change t) = t)
    (preserves : ∀ t, Guarded t → Guarded (change t)) :
    Coverage (fun w => change ∘ fields w) := by
  constructor
  · intro a b c
    obtain ⟨w, ha, hb, hc⟩ := cover.ordinary (change a) (change b) (change c)
    exact ⟨w, (congrArg change ha).trans (involutive a),
      (congrArg change hb).trans (involutive b), (congrArg change hc).trans (involutive c)⟩
  · intro d hd
    obtain ⟨w, hw⟩ := cover.guarded (change d) (preserves d hd)
    exact ⟨w, (congrArg change hw).trans (involutive d)⟩
  · exact fun w => preserves _ (cover.safe w)

/-- Dictionary proofs for the ten guarded equations. -/
abbrev Proves {Word : Type u} := @ProvesFrom Word equations

namespace Proves

def congruence {Word : Type u} (fields : Word → Fin 4 → RawTerm) : TermCongruence where
  r := Proves fields
  iseqv := ⟨ProvesFrom.refl, ProvesFrom.symm, ProvesFrom.trans⟩
  context := fun ctx {_ _} proof => ProvesFrom.context ctx proof

end Proves

private theorem expand_vals {A : Type} (v : Fin 4 → A) :
    v = NativeAlgebra.valuation (v 0) (v 1) (v 2) (v 3) := by
  funext i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> rfl

private def ordinaryRows : List OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation :=
  [converse_nand, right_identity, stage_equation, boolean_left, product_assoc,
   domain, boolean_right, domain_closure, membership_seed]

private theorem cases_rows {e : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation} (h : e ∈ equations) :
    e ∈ ordinaryRows ∨ e = guarded_bundle := by
  simp only [equations, ordinaryRows, List.mem_cons, List.not_mem_nil, or_false] at *
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Satisfaction of a single template equation by a supplied valuation. -/
def Row {A : Type} (M : NativeAlgebra A) (e : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation) (v : Fin 4 → A) : Prop :=
  M.eval v e.1 = M.eval v e.2

private theorem ordinary_ignores_fourth {A : Type} (M : NativeAlgebra A) {e : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation}
    (h : e ∈ ordinaryRows) (a b c d d' : A) :
    Row M e (NativeAlgebra.valuation a b c d) ↔ Row M e (NativeAlgebra.valuation a b c d') := by
  simp only [ordinaryRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem ordinary_mem {e : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation} (h : e ∈ ordinaryRows) : e ∈ equations := by
  simp only [equations, ordinaryRows, List.mem_cons, List.not_mem_nil, or_false] at *
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

namespace Semantics

variable {A : Type} {M : NativeAlgebra A}

private theorem meet_eq_top (laws : MeredithLaws M.meet M.neg) {x y : A} :
    M.meet x y = M.topValue ↔ x = M.topValue ∧ y = M.topValue := by
  constructor
  · intro h
    have left := laws.inf_le_left x y
    have right := laws.inf_le_right x y
    rw [h] at left right
    exact ⟨laws.le_antisymm (laws.le_top M.membership x) left,
      laws.le_antisymm (laws.le_top M.membership y) right⟩
  · rintro ⟨rfl, rfl⟩
    exact laws.idempotent _

private def OrdinaryFactors (M : NativeAlgebra A) (a b c : A) : Prop :=
  let v := NativeAlgebra.valuation a b c a
  M.eval v factorImage = M.topValue ∧ M.eval v factorAdjunction = M.topValue ∧
    M.eval v factorCoverage = M.topValue ∧ M.eval v factorFunction = M.topValue ∧
    M.eval v factorExtensionality = M.topValue

private def GuardedFactor (M : NativeAlgebra A) (d : A) : Prop :=
  M.eval (NativeAlgebra.valuation d d d d) factorPreservation = M.topValue

private theorem unbundle (laws : MeredithLaws M.meet M.neg) (a b c d : A) :
    Row M guarded_bundle (NativeAlgebra.valuation a b c d) ↔ OrdinaryFactors M a b c ∧ GuardedFactor M d := by
  let v := NativeAlgebra.valuation a b c d
  change (M.meet (M.eval v factorImage) (M.meet (M.eval v factorAdjunction)
    (M.meet (M.eval v factorPreservation) (M.meet (M.eval v factorCoverage)
      (M.meet (M.eval v factorFunction) (M.eval v factorExtensionality))))) =
      M.nand (M.neg M.membership) M.membership) ↔ _
  rw [M.top_literal laws]
  simp only [meet_eq_top laws]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
  constructor
  · rintro ⟨i,j,p,k,f,e⟩
    exact ⟨⟨i,j,k,f,e⟩,p⟩
  · rintro ⟨⟨i,j,k,f,e⟩,p⟩
    exact ⟨i,j,p,k,f,e⟩

/-- Each guarded ground equation follows from the dictionary rows. First recover
the two Meredith identities, then split the Boolean meet in the bundled row. -/
theorem recover {Word : Type u} (fields : Word → Fin 4 → A) (safe : A → Prop)
    (abc : ∀ a b c, ∃ w, fields w 0 = a ∧ fields w 1 = b ∧ fields w 2 = c)
    (ds : ∀ d, safe d → ∃ w, fields w 3 = d)
    (rows : ∀ e ∈ equations, ∀ w, Row M e (fields w)) :
    ∀ e ∈ equations, ∀ a b c d, safe d → Row M e (NativeAlgebra.valuation a b c d) := by
  have has (e) (he : e ∈ ordinaryRows) (a b c d : A) : Row M e (NativeAlgebra.valuation a b c d) := by
    obtain ⟨w, h₁, h₂, h₃⟩ := abc a b c
    have rwrd := rows e (ordinary_mem he) w
    rw [expand_vals (fields w), h₁, h₂, h₃] at rwrd
    exact (ordinary_ignores_fourth M he _ _ _ _ _).mp rwrd
  have laws : MeredithLaws M.meet M.neg := by
    apply meredithLaws
    · intro x y
      exact (has boolean_left (by simp [ordinaryRows]) x y x x).symm
    · intro x y z
      exact (has boolean_right (by simp [ordinaryRows]) x y z x).symm
  have factors (w : Word) :
      OrdinaryFactors M (fields w 0) (fields w 1) (fields w 2) ∧ GuardedFactor M (fields w 3) := by
    have eq := rows guarded_bundle (by simp [equations]) w
    rw [expand_vals (fields w)] at eq
    exact (unbundle laws ..).mp eq
  intro e he a b c d hd
  rcases cases_rows he with h | rfl
  · exact has _ h _ _ _ _
  · obtain ⟨w, rfl, rfl, rfl⟩ := abc a b c
    obtain ⟨z, rfl⟩ := ds d hd
    exact (unbundle laws ..).mpr ⟨(factors w).1, (factors z).2⟩

end Semantics

/-- Separate ordinary and guarded coverage recovers full ground derivability. -/
theorem proves_iff_derives {Word : Type u} {fields : Word → Fin 4 → RawTerm}
    (cover : Coverage fields) (s t : RawTerm) :
    Proves fields s t ↔ Derives s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ i j => exact .trans i j
    | row he w => exact .instanceOf he (fields w) (cover.safe w)
    | context ctx _ ih => exact .context ctx ih
  · intro h
    let quotient := Proves.congruence fields
    let M := quotient.termAlgebra
    let v := fun w => quotient.classOf ∘ fields w
    have models : M.Models := by
      refine ⟨?_, M.safe_seed⟩
      apply Semantics.recover v M.SafeValue
      · intro a b c
        induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        induction c using Quotient.inductionOn with | _ c =>
        obtain ⟨w, ha, hb, hc⟩ := cover.ordinary a b c
        exact ⟨w, congrArg quotient.classOf ha, congrArg quotient.classOf hb,
          congrArg quotient.classOf hc⟩
      · rintro _ ⟨d, guard, rfl⟩
        obtain ⟨w, hd⟩ := cover.guarded d guard
        exact ⟨w, (congrArg quotient.classOf hd).trans (quotient.evalRaw_termAlgebra d).symm⟩
      · intro e he w
        have row := (quotient.class_eq_iff).mpr (ProvesFrom.row he w)
        rw [← quotient.evalRaw_termAlgebra, ← quotient.evalRaw_termAlgebra,
          NativeAlgebra.eval_instantiate, NativeAlgebra.eval_instantiate] at row
        have valuation : (quotient.termAlgebra).evalRaw ∘ fields w = v w :=
          funext fun i => quotient.evalRaw_termAlgebra _
        exact valuation ▸ row
    have equality := h.sound models
    exact (quotient.class_eq_iff).mp (by
      simpa only [M, quotient.evalRaw_termAlgebra] using equality)

end OpenTuring.Calculus.RelationEquations.Guarded.Dictionary
