module

public import ZF171.Interpretation.WitnessHulls
public import OpenTuring.Logic.Membership.TheorySemantics
public import OpenTuring.Theory.ZF.Basic

open OpenTuring.Logic.Membership

/-! Every ordinary definable relation in a structured CGB2 model has a
pointed hull. The preferred-target argument follows the ZF180 version of
James Chang’s GateHull.ofWitnessHulls in
OpenTuring/SetTheory/GateModel/Hull.lean. This is a theorem about
external structures and a finite formula for the relation.

The distinguished matrix slots are 0 for target, 1 for source, and 2 for
the hull. All parameters use even slots from 4 on. Odd slots from 3 on
are reserved for binders so the compiler avoids variable capture. -/

@[expose] public section
namespace ZF171.HullInterpretation
open OpenTuring.ClassicalProof.Named
variable {V : Type u} {E : V → V → Prop} {R : V → V → Prop}

open OpenTuring.Theory.ZF

private def named (n : Nat) (ρ : Nat → Nat) : Formula → FOFormula
  | .bot => .bot
  | .eq x y => .eq (ρ x) (ρ y)
  | .mem x y => .mem (ρ x) (ρ y)
  | .and p q => (named n ρ p).and (named n ρ q)
  | .or p q => (named n ρ p).or (named n ρ q)
  | .imp p q => .imp (named n ρ p) (named n ρ q)
  | .all p => .all (2*n+3) (named (n+1) (pushValue ρ (2*n+3)) p)
  | .ex p => .ex (2*n+3) (named (n+1) (pushValue ρ (2*n+3)) p)

private theorem named_reserves {n : Nat} {ρ : Nat → Nat} (hr : ∀ i, ρ i ≠ 2) (p : Formula) :
    (named n ρ p).usesVar 2 = false := by
  induction p generalizing n ρ with
  | bot => rfl
  | eq i j | mem i j => simp [named, FOFormula.usesVar, natEq_false_of_ne (hr i).symm,
      natEq_false_of_ne (hr j).symm]
  | imp p q ip iq | and p q ip iq | or p q ip iq =>
    simp [named, FOFormula.and, FOFormula.or, FOFormula.not, FOFormula.usesVar, ip hr, iq hr]
  | all p ih | ex p ih =>
    have hn : 2 ≠ 2*n+3 := by omega
    have hr' : ∀ i, pushValue ρ (2*n+3) i ≠ 2 := by
      intro i; cases i with
      | zero => exact hn.symm
      | succ j => exact hr j
    simp [named, FOFormula.ex, FOFormula.not, FOFormula.usesVar, natEq_false_of_ne hn,
      ih hr']

private def Fresh (n : Nat) (ρ : Nat → Nat) : Prop :=
  ∀ k i, n ≤ k → ρ i ≠ 2*k+3

private theorem interpret_named (n : Nat) (ρ : Nat → Nat) (p : Formula) (fresh : Fresh n ρ)
    (v : Nat → V) : Holds E v (named n ρ p) ↔ eval E p (v ∘ ρ) := by
  classical
  induction p generalizing n ρ v with
  | bot | eq | mem => rfl
  | imp p q ip iq => exact imp_congr (ip _ _ fresh _) (iq _ _ fresh _)
  | and p q ip iq => exact (holds_and E _ _ _).trans (and_congr (ip _ _ fresh _) (iq _ _ fresh _))
  | or p q ip iq =>
    change (¬Holds E v (named n ρ p) → Holds E v (named n ρ q)) ↔ _
    rw [ip _ _ fresh _, iq _ _ fresh _]
    change (¬_ → _) ↔ _ ∨ _
    grind
  | all p ih | ex p ih =>
    have hf : Fresh (n+1) (pushValue ρ (2*n+3)) := by
      intro k i hk; cases i with
      | zero => change 2*n+3 ≠ 2*k+3; omega
      | succ j => exact fresh k j (by omega)
    have hv (x : V) : (Function.update v (2*n+3) x) ∘ pushValue ρ (2*n+3) =
        pushValue (v ∘ ρ) x := by
      funext i; cases i with
      | zero => exact Function.update_self ..
      | succ j => exact Function.update_of_ne (fresh n j (by omega)) ..
    first
    | change (∀ x, _) ↔ ∀ x, _
      apply forall_congr'; intro x
      simpa only [hv] using ih _ _ hf (Function.update v (2*n+3) x)
    | rw [named, holds_ex]
      apply exists_congr; intro x
      simpa only [hv] using ih _ _ hf (Function.update v (2*n+3) x)

private def slot : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => 2*i+4

/-- Definability by an ordinary membership formula with two distinguished
variables and finitely many parameters (a formula can read only finitely
many slots of the assignment). -/
def DefRel (E : V → V → Prop) (R : V → V → Prop) : Prop :=
  ∃ (p : Formula) (v : Nat → V), ∀ x y, eval E p (pushValue (pushValue v y) x) ↔ R x y

/-- Any model of the named CGB2 axioms provides unpointed hulls for every
relation definable in the ordinary de Bruijn syntax of first-order ZF. -/
theorem ordinary_witness_hulls
    (model : ∀ p, CGB2Ax p → ∀ t : Nat → V, Holds E t p)
    (definable : DefRel E R) (seed : V) : ∃ C, WitnessHull E R seed C := by
  obtain ⟨p, v, hv⟩ := definable
  let φ := named 0 slot p
  let s : Nat → V := fun j => v ((j - 4)/2)
  apply witnessHulls_of_cgb2 (s := s) (φ := φ) model ?_ ?_ seed
  · apply named_reserves
    intro i
    rcases i with _ | ⟨_ | i⟩ <;> simp only [slot] <;> omega
  · intro t ht
    have hf : Fresh 0 slot := by
      intro k i _
      rcases i with _ | ⟨_ | i⟩ <;> simp only [slot] <;> omega
    have he : t ∘ slot = pushValue (pushValue v (t 0)) (t 1) := by
      funext i
      rcases i with _ | ⟨_ | i⟩
      · rfl
      · rfl
      · change t (2*i+4) = v i
        rw [ht _ (by omega)]
        change v ((2*i+4-4)/2) = v i
        congr 1; omega
    exact (interpret_named 0 slot p hf t).trans (he ▸ hv _ _)

private def preferred (R : V → V → Prop) (v x y : V) : Prop := R x y ∧ (y = v ∨ ¬ R x v)

private theorem definable_preferred (h : DefRel E R) (v : V) : DefRel E (preferred R v) := by
  obtain ⟨p,s,h⟩ := h
  let skip : Nat → Nat | 0 => 0 | 1 => 1 | i+2 => i+3
  let atTarget : Nat → Nat | 0 => 0 | 1 => 2 | i+2 => i+3
  refine ⟨.and (rename skip p) (.or (.eq 1 2) (.imp (rename atTarget p) .bot)),
    pushValue s v, ?_⟩
  intro x y
  let w := pushValue (pushValue (pushValue s v) y) x
  have hs : w ∘ skip = pushValue (pushValue s y) x := by
    funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
  have ht : w ∘ atTarget = pushValue (pushValue s v) x := by
    funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
  change (eval E (rename skip p) w ∧ (y=v ∨ ¬eval E (rename atTarget p) w)) ↔ _
  rw [OpenTuring.Logic.Membership.eval_rename, OpenTuring.Logic.Membership.eval_rename,hs,ht,h,h]
  rfl

/-- The point can be chosen in advance wherever it is a witness.
This is the semantic gate used by the definable well-founded-part
interpretation of ordinary ZF. -/
theorem ordinary_pointed_hulls
    (model : ∀ p, CGB2Ax p → ∀ t : Nat → V, Holds E t p)
    (definable : DefRel E R) (seed target : V) :
    ∃ C, (R seed target → E target C) ∧ HullClosed E R C := by
  classical
  obtain ⟨C, first, closed⟩ := ordinary_witness_hulls model (definable_preferred definable target) seed
  have domain (x : V) (h : ∃ y, R x y) : ∃ y, preferred R target x y := by
    by_cases h' : R x target
    · exact ⟨target, h', Or.inl rfl⟩
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy, Or.inr h'⟩
  refine ⟨C, ?_, ?_⟩
  · intro h
    obtain ⟨y,hy,_,equal⟩ := first ⟨target,h,Or.inl rfl⟩
    exact (equal.resolve_right (fun bad => bad h)) ▸ hy
  · intro z hz
    obtain ⟨⟨p,hp,_⟩,rest⟩ := closed z hz
    refine ⟨⟨p,hp⟩, ?_⟩
    intro x hsub hx
    obtain ⟨y,hy,rel,_⟩ := rest x hsub (domain _ hx)
    exact ⟨y,hy,rel⟩

end ZF171.HullInterpretation
