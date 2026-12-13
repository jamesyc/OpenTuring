module
public import OpenTuring.SetTheory.Rank.FoundationSemantics
public import OpenTuring.SetTheory.Classes.OrdinalShift

@[expose] public section

/-! Every finite-parameter stage formula has a native ambient definition.
Quantifiers are restricted to the actual model object naming the stage. -/
namespace OpenTuring.SetTheory.Rank.Stage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes.FiniteGame
variable {V : Type} [SetStructure V]

abbrev Point (d : V) := {x : V // x∈d}
abbrev relation (d : V) := fun x y : Point d => x.val∈y.val

def relative (d : V) : {n : Nat} → Formula n → (Fin n → V) → Prop
  | _,.mem i j,v => v i∈v j
  | _,.bot,_ => False
  | _,.imp p q,v => relative d p v → relative d q v
  | _,.ex p,v => ∃ x∈d, relative d p (Fin.cases x v)

theorem relative_definable (d : V) {n} (p : Formula n) :
    (ℒₛₑₜ).Definable (relative d p) := by
  induction p with
  | mem i j => dsimp [relative]; definability
  | bot => exact Language.Definable.const False
  | imp p q hp hq => exact hp.imp hq
  | @ex n p ih =>
    apply Language.Definable.exs
    have both : (ℒₛₑₜ).Definable (fun v : Fin (n+1) → V => v 0∈d ∧ relative d p v) :=
      (show (ℒₛₑₜ).Definable (fun v : Fin (n+1) → V => v 0∈d) from by definability).and ih
    apply both.of_iff
    intro v
    have same : Fin.cases (v 0) (fun i => v i.succ) = v := by
      funext i; cases i using Fin.cases <;> rfl
    simp only [same]

theorem relative_eval (d : V) {n} (p : Formula n) (v : Fin n → Point d) :
    relative d p (fun i => (v i).val) ↔ p.eval (relation d) v := by
  induction p with
  | mem i j => rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | @ex n p ih =>
    change (∃ x∈d, relative d p (Fin.cases x (fun i => (v i).val))) ↔
      ∃ x : Point d, p.eval (relation d) (Fin.cases x v)
    have env (x : Point d) : (fun i : Fin (n+1) => (Fin.cases x v i : Point d).val) = Fin.cases x.val (fun i => (v i).val) := by
      funext i; cases i using Fin.cases <;> rfl
    have read (x : Point d) : relative d p (Fin.cases x.val (fun i => (v i).val)) ↔
        p.eval (relation d) (Fin.cases x v) := by simpa only [env] using ih (Fin.cases x v)
    exact ⟨fun ⟨x,hx,yes⟩ => ⟨⟨x,hx⟩,(read ⟨x,hx⟩).mp yes⟩,
      fun ⟨x,yes⟩ => ⟨x.val,x.property,(read x).mpr yes⟩⟩

theorem predicate_extension {d : V} {p : Point d → Prop}
    (defined : OrdinalShift.Definable (relation d) p) :
    ∃ P : V → Prop, (ℒₛₑₜ-predicate P) ∧ ∀ x : Point d, P x.val ↔ p x := by
  obtain ⟨n,φ,v,reads⟩ := defined
  let P (x : V) := relative d φ (Fin.cases x (fun i => (v i).val))
  refine ⟨P,?_,fun x => ?_⟩
  · apply (relative_definable d φ).substitution
    intro i
    cases i using Fin.cases with
    | zero => exact Language.DefinableFunction.projection 0
    | succ i => exact Language.DefinableFunction.const (v i).val
  · have env : (fun i : Fin (n+1) => (Fin.cases x v i : Point d).val) = Fin.cases x.val (fun i => (v i).val) := by
      funext i; cases i using Fin.cases <;> rfl
    have read : P x.val ↔ φ.eval (relation d) (Fin.cases x v) := by
      simpa only [P,env] using relative_eval d φ (Fin.cases x v)
    exact read.trans (reads x)

end OpenTuring.SetTheory.Rank.Stage
