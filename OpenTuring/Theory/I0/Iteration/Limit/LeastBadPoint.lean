module
public import OpenTuring.Theory.I0.Iteration.Limit.BadPredecessor

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines cumulativeLevel_covers)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A fixed formula of the constructible model, evaluated on ambient
arguments. Its graph can be used in Separation and internal induction. -/
@[expose] noncomputable def InConstructible {k : Nat} (X : V) (φ : SetTheorySemisentence k) (v : Fin k → V) : Prop :=
  (TransitiveClass.relativize (RelativeConstructible X) (lower φ id Empty.elim)).Eval v id

theorem inConstructible_definable {k : Nat} (X : V) (φ : SetTheorySemisentence k) :
    (ℒₛₑₜ).Definable (InConstructible X φ) := ⟨_, fun _ => Iff.rfl⟩

theorem inConstructible_iff {X : V} {k : Nat} (φ : SetTheorySemisentence k) (v : Fin k → ConstructiblePoint X) :
    InConstructible X φ (fun i => (v i).val) ↔ φ.Evalb v := by
  have read := TransitiveClass.relativize_eval (P := RelativeConstructible X) (lower φ id Empty.elim) v
  apply read.trans
  simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using lower_eval φ id Empty.elim v

def levelMemberDef : SetTheorySemisentence 2 := “x a. ∃ L, !cumulativeLevelDef L a ∧ x ∈ L”

theorem in_class_level_iff {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (x a : ConstructiblePoint X) :
    InConstructible X levelMemberDef ![x.val,a.val] ↔ x ∈ cumulativeLevel a := by
  have env : (fun i : Fin 2 => (![x,a] i).val) = ![x.val,a.val] := by funext i; fin_cases i <;> rfl
  rw [← env]
  exact (inConstructible_iff levelMemberDef ![x,a]).trans (by simp [levelMemberDef,cumulativeLevel_defines.iff])

/-- Globally minimize the constructible rank of a bad point at the
specified time, before choosing any supports for that point or a predecessor. -/
theorem least_bad_point {X history n : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {x : ConstructiblePoint X}
    (bad : BadAt X history (⟨n,x.val⟩ₖ : V)) :
    ∃ level : Ordinal (ConstructiblePoint X), ∃ y ∈ cumulativeLevel level.val,
      BadAt X history (⟨n,y.val⟩ₖ : V) ∧ ∀ b ∈ level.val, ∀ z ∈ cumulativeLevel b, ¬BadAt X history (⟨n,z.val⟩ₖ : V) := by
  let Point := ConstructiblePoint X
  let P (a : V) := ∃ y, RelativeConstructible X y ∧ InConstructible X levelMemberDef ![y,a] ∧
    BadAt X history (⟨n,y⟩ₖ : V)
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := (relativeConstructible_defines (V := V)).to_definable
    letI := (badAt_defines (V := V)).to_definable
    have levelDef : ℒₛₑₜ-relation[V] (fun y a => InConstructible X levelMemberDef ![y,a]) := by
      apply (inConstructible_definable X levelMemberDef).of_iff
      intro v
      change InConstructible X levelMemberDef ![v 0,v 1] ↔ InConstructible X levelMemberDef v
      rw [← Matrix.fun_eq_vec_two v]
    unfold P
    definability
  obtain ⟨α,hx⟩ := cumulativeLevel_covers x
  have ord := (TransitiveClass.ordinal_iff α.val).mp α.ordinal
  obtain ⟨β,hit,minimal⟩ := exists_minimal P defined ⟨ord.toOrdinal,x.val,x.property,(in_class_level_iff x α.val).mpr hx,bad⟩
  let b : Point := ⟨β,OpenTuring.SetTheory.Classes.ordinal_in_class X β⟩
  obtain ⟨y,known,inside,atY⟩ := hit
  let z : Point := ⟨y,known⟩
  refine ⟨((TransitiveClass.ordinal_iff b).mpr β.ordinal).toOrdinal,z,(in_class_level_iff z b).mp inside,atY,?_⟩
  intro a ha q hq badQ
  let h : Ordinal V := ⟨a.val, β.ordinal.of_mem (show a.val ∈ β.val from ha)⟩
  exact not_lt_of_ge (minimal h ⟨q.val,q.property,(in_class_level_iff q a).mpr hq,badQ⟩)
    (show a.val ∈ β.val from ha)

end OpenTuring.Theory.I0.Iteration
