module
public import OpenTuring.SetTheory.Classes.ModelLocalEvaluation

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.Membership.Formula

open OpenTuring.Logic.FirstOrder

/-- The number of fresh slots needed along any branch. -/
def bindingDepth : Formula → Nat
  | .bot | .mem _ _ | .eq _ _ => 0
  | .and p q | .or p q | .imp p q => max p.bindingDepth q.bindingDepth
  | .all p | .ex p => p.bindingDepth + 1

def evalOn {V : Type v} (E : V → V → Prop) (domain : V → Prop) : Formula → (Nat → V) → Prop
  | .bot, _ => False
  | .mem a b, env => E (env a) (env b)
  | .eq a b, env => env a = env b
  | .and p q, env => evalOn E domain p env ∧ evalOn E domain q env
  | .or p q, env => evalOn E domain p env ∨ evalOn E domain q env
  | .imp p q, env => evalOn E domain p env → evalOn E domain q env
  | .all p, env => ∀ x, domain x → evalOn E domain p (Membership.pushValue env x)
  | .ex p, env => ∃ x, domain x ∧ evalOn E domain p (Membership.pushValue env x)

def toLocal {arity : Nat} (positive : 0 < arity) :
    Formula → Nat → (Nat → Fin arity) → LocalFormula arity
  | .bot, _, _ => .neg (.equal ⟨0,positive⟩ ⟨0,positive⟩)
  | .mem a b, _, slots => .member (slots a) (slots b)
  | .eq a b, _, slots => .equal (slots a) (slots b)
  | .and p q, next, slots => .conj (toLocal positive p next slots) (toLocal positive q next slots)
  | .or p q, next, slots =>
    .neg (.conj (.neg (toLocal positive p next slots)) (.neg (toLocal positive q next slots)))
  | .imp p q, next, slots =>
    .neg (.conj (toLocal positive p next slots) (.neg (toLocal positive q next slots)))
  | .all p, next, slots =>
    let index : Fin arity := ⟨next % arity, Nat.mod_lt _ positive⟩
    .neg (.bind index (.neg (toLocal positive p (next + 1) (Membership.pushValue slots index))))
  | .ex p, next, slots =>
    let index : Fin arity := ⟨next % arity, Nat.mod_lt _ positive⟩
    .bind index (toLocal positive p (next + 1) (Membership.pushValue slots index))

private theorem extend_slot {arity next : Nat} (positive : 0 < arity) (room : next < arity)
    {slots : Nat → Fin arity} (assigned : ∀ i, (slots i).val < next) :
    ∀ i, (Membership.pushValue slots ⟨next % arity, Nat.mod_lt _ positive⟩ i).val < next + 1 := by
  intro i
  cases i with
  | zero => simp [Membership.pushValue, Nat.mod_eq_of_lt room]
  | succ i => exact Nat.lt_succ_of_lt (assigned i)

private theorem evaluation_slot {V : Type v} {arity next : Nat}
    (positive : 0 < arity) (room : next < arity) {slots : Nat → Fin arity}
    (assigned : ∀ i, (slots i).val < next) (env : Fin arity → V) (x : V) :
    OpenTuring.Store.set env ⟨next % arity, Nat.mod_lt _ positive⟩ x ∘
      Membership.pushValue slots ⟨next % arity, Nat.mod_lt _ positive⟩ =
        Membership.pushValue (env ∘ slots) x := by
  funext i
  cases i with
  | zero => simp [Membership.pushValue, OpenTuring.Store.set]
  | succ i =>
    have distinct : slots i ≠ ⟨next % arity, Nat.mod_lt _ positive⟩ := by
      intro same
      have h := congrArg Fin.val same
      exact (Nat.ne_of_lt (assigned i)) (h.trans (Nat.mod_eq_of_lt room))
    simp [Membership.pushValue, OpenTuring.Store.set, distinct]

theorem eval_toLocal {V : Type v} (E : V → V → Prop) (domain : V → Prop) {arity : Nat}
    (positive : 0 < arity) (p : Formula) (next : Nat) (slots : Nat → Fin arity)
    (assigned : ∀ i, (slots i).val < next) (room : next + p.bindingDepth ≤ arity)
    (env : Fin arity → V) :
    LocalFormula.eval E domain (p.toLocal positive next slots) env ↔ p.evalOn E domain (env ∘ slots) := by
  classical
  induction p generalizing next slots env with
  | bot => simp [toLocal, LocalFormula.eval, evalOn]
  | mem | eq => rfl
  | and p q ip iq =>
    exact and_congr (ip next slots assigned (by simp [bindingDepth] at room; omega) env)
      (iq next slots assigned (by simp [bindingDepth] at room; omega) env)
  | or p q ip iq =>
    simp only [toLocal, LocalFormula.eval, evalOn,
      ip next slots assigned (by simp [bindingDepth] at room; omega) env,
      iq next slots assigned (by simp [bindingDepth] at room; omega) env]
    by_cases h : p.evalOn E domain (env ∘ slots) <;> simp [h]
  | imp p q ip iq =>
    simp only [toLocal, LocalFormula.eval, evalOn, not_and, Classical.not_not]
    exact imp_congr (ip next slots assigned (by simp [bindingDepth] at room; omega) env)
      (iq next slots assigned (by simp [bindingDepth] at room; omega) env)
  | all p ih =>
    have available : next < arity := by simp [bindingDepth] at room; omega
    simp only [toLocal, LocalFormula.eval, evalOn, not_exists, not_and, Classical.not_not]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    exact (ih _ _ (extend_slot positive available assigned)
      (by simp [bindingDepth] at room; omega) _).trans
        (by rw [evaluation_slot positive available assigned env x])
  | ex p ih =>
    have available : next < arity := by simp [bindingDepth] at room; omega
    simp only [toLocal, LocalFormula.eval, evalOn]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    exact (ih _ _ (extend_slot positive available assigned)
      (by simp [bindingDepth] at room; omega) _).trans
        (by rw [evaluation_slot positive available assigned env x])

theorem evalOn_congr_bound {V : Type v} {E : V → V → Prop} {domain : V → Prop}
    (p : Formula) {n : Nat} (bounded : Bound p n) {source target : Nat → V}
    (same : ∀ i, i < n → source i = target i) :
    p.evalOn E domain source ↔ p.evalOn E domain target := by
  induction p generalizing n source target with
  | bot => rfl
  | mem a b | eq a b =>
    simp only [Bound] at bounded
    simp [evalOn, same a bounded.1, same b bounded.2]
  | and p q ip iq => exact and_congr (ip bounded.1 same) (iq bounded.2 same)
  | or p q ip iq => exact or_congr (ip bounded.1 same) (iq bounded.2 same)
  | imp p q ip iq => exact imp_congr (ip bounded.1 same) (iq bounded.2 same)
  | all p ih =>
    simp only [evalOn]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply ih bounded
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact same i (Nat.lt_of_succ_lt_succ hi)
  | ex p ih =>
    simp only [evalOn]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    apply ih bounded
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact same i (Nat.lt_of_succ_lt_succ hi)

theorem evalOn_subtype {V : Type v} (E : V → V → Prop) (domain : V → Prop)
    (p : Formula) (env : Nat → {x : V // domain x}) :
    p.evalOn E domain (Subtype.val ∘ env) ↔
      Membership.eval (fun x y : {x : V // domain x} => E x.val y.val) p env := by
  have push (s : Nat → {x : V // domain x}) (x : {x : V // domain x}) :
      Subtype.val ∘ Membership.pushValue s x =
        Membership.pushValue (Subtype.val ∘ s) x.val := by
    funext i
    cases i <;> rfl
  induction p generalizing env with
  | bot | mem => rfl
  | eq => exact Subtype.ext_iff.symm
  | and p q ip iq => exact and_congr (ip _) (iq _)
  | or p q ip iq => exact or_congr (ip _) (iq _)
  | imp p q ip iq => exact imp_congr (ip _) (iq _)
  | all p ih =>
    constructor
    · intro h x
      exact (ih (Membership.pushValue env x)).mp (by rw [push]; exact h x.val x.property)
    · intro h x hx
      rw [← push env ⟨x,hx⟩]
      exact (ih (Membership.pushValue env ⟨x,hx⟩)).mpr (h ⟨x,hx⟩)
  | ex p ih =>
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨⟨x,hx⟩,(ih (Membership.pushValue env ⟨x,hx⟩)).mp (by rw [push]; exact h)⟩
    · rintro ⟨x,h⟩
      exact ⟨x.val,x.property,by
        rw [← push env x]
        exact (ih (Membership.pushValue env x)).mpr h⟩

end OpenTuring.Logic.Membership.Formula

namespace OpenTuring.SquareRepresentation.SquareContext

open OpenTuring.Calculus.RelationEquations OpenTuring.Logic OpenTuring.Logic.FirstOrder

variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

/-- A set-coded elementary self-map preserves each external membership formula.
The bound supplies enough slots for its free variables and every binder. -/
theorem embedding_preserves_formula {w stage j : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w)
    (mapping : Internal.FunctionInto N.mem j stage stage)
    (elementary : Internal.InternallyElementaryOn N.mem w stage j)
    (p : Membership.Formula) {n : Nat} (bounded : Membership.Bound p n)
    (source target : Nat → V) (inside : ∀ i, N.mem (source i) stage)
    (maps : ∀ i, OpenTuring.SetTheory.Arithmetic.At N.mem j (source i) (target i)) :
    p.evalOn N.mem (fun x => N.mem x stage) source ↔
      p.evalOn N.mem (fun x => N.mem x stage) target := by
  let next := n + 1
  let arity := next + p.bindingDepth
  have positive : 0 < arity := by dsimp [arity, next]; omega
  have positiveNext : 0 < next := Nat.zero_lt_succ _
  let slots (i : Nat) : Fin arity :=
    ⟨i % next, Nat.lt_of_lt_of_le (Nat.mod_lt _ positiveNext) (Nat.le_add_right _ _)⟩
  let a (i : Fin arity) := source i.val
  let b (i : Fin arity) := target i.val
  have assigned (i : Nat) : (slots i).val < next := Nat.mod_lt _ positiveNext
  have eqA (i : Nat) (hi : i < n) : (a ∘ slots) i = source i := by
    change source (i % next) = source i
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hi)]
  have eqB (i : Nat) (hi : i < n) : (b ∘ slots) i = target i := by
    change target (i % next) = target i
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hi)]
  have preserved := N.embedding_preserves_local omega mapping elementary
    (p.toLocal positive next slots) a b (fun i => inside i.val) (fun i => maps i.val)
  have read s := p.eval_toLocal N.mem (fun x => N.mem x stage) positive next slots assigned (Nat.le_refl _) s
  exact (p.evalOn_congr_bound bounded eqA).symm.trans
    ((read a).symm.trans (preserved.trans ((read b).trans (p.evalOn_congr_bound bounded eqB))))

end OpenTuring.SquareRepresentation.SquareContext
