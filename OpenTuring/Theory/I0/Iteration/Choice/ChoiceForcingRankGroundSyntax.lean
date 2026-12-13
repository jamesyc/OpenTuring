module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCritical

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure

variable {V : Type} [SetStructure V]
local notation "Pt" => Domain (fun x y : V => x ∈ y)

def evalIn (D : V) {n : Nat} (φ : Formula n) (v : Fin n → V) : Prop :=
  φ.restrictTo.eval (· ∈ ·) (Fin.snoc v D)

theorem evalIn_points {D : V} {n} (φ : Formula n) (v : Fin n → Pt D) :
    evalIn D φ (Subtype.val ∘ v) ↔ φ.eval (domainMem D) v :=
  φ.eval_restrictTo (· ∈ ·) D v

theorem evalIn_defined (D : V) {n} (φ : Formula n) : (ℒₛₑₜ).Definable (evalIn D φ) := by
  let args : Fin (n+1) → SetTheorySemiterm V n := Fin.snoc (fun i => #i) (&D)
  refine ⟨(Rew.embSubsts args) ▹ toFormula φ.restrictTo,fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have vec : Semiterm.val v id ∘ args = Fin.snoc v D := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [args]
    | cast i => simp [args]
  rw [vec]
  exact toFormula_eval _ _

private theorem attach_comps {n k} (params : Fin k → V) (i : Fin (k+n)) :
    (ℒₛₑₜ).DefinableFunction (fun v : Fin n → V => attach v params i) := by
  have coords (a : Fin (n+k)) : (ℒₛₑₜ).DefinableFunction (fun v : Fin n → V => Fin.append v params a) := by
    refine Fin.addCases (m := n) (n := k) (fun h => ?_) (fun t => ?_) a
    · simpa only [Fin.append_left] using (DefinableFunction.projection (L := ℒₛₑₜ) (M := V) h)
    · simpa only [Fin.append_right] using (DefinableFunction.const (L := ℒₛₑₜ) (k := n) (params t))
  exact coords (Fin.cast (Nat.add_comm k n) i)

private theorem attach_map {D : V} {n k} (v : Fin n → Pt D) (p : Fin k → Pt D) :
    attach (Subtype.val ∘ v) (Subtype.val ∘ p) = Subtype.val ∘ attach v p := by
  funext i
  have entry (j : Fin (n+k)) : Fin.append (Subtype.val ∘ v) (Subtype.val ∘ p) j = (Fin.append v p j).val := by
    cases j using Fin.addCases with
    | left j => simp
    | right j => simp
  exact entry (Fin.cast (Nat.add_comm k n) i)

/-- A relation with parameters in a set domain can be evaluated by
one ambient definable predicate on the underlying values. -/
theorem lift_definable {D : V} [Nonempty (Pt D)] {n : Nat} (R : (Fin n → Pt D) → Prop)
    (defined : (ℒₛₑₜ).Definable R) :
    ∃ P : (Fin n → V) → Prop, (ℒₛₑₜ).Definable P ∧ ∀ v, P (Subtype.val ∘ v) ↔ R v := by
  obtain ⟨φ,read⟩ := defined
  obtain ⟨k,ψ,params,meaning⟩ := with_parameters φ
  let P (v : Fin n → V) := evalIn D ψ (attach v (Subtype.val ∘ params))
  have expression := evalIn_defined D ψ
  have defP : (ℒₛₑₜ).Definable P := Definable.substitution expression (attach_comps (Subtype.val ∘ params))
  refine ⟨P,defP,fun v => ?_⟩
  unfold P
  rw [attach_map]
  exact (evalIn_points _ _).trans ((meaning v).trans (read v))

end OpenTuring.Theory.I0.Iteration.RankGround
