module
public import OpenTuring.Arithmetic.Model.PA.OrderedInduction
public import Foundation.FirstOrder.Arithmetic.Schemata

/-! The existing bounded PA model viewed in Foundation's arithmetic language.
The underlying operations are unchanged. Full Foundation-formula induction
is derived through finite arithmetic definability on the original carrier. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model.OrderedCarrier
open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.FirstOrder
variable {A : Type u} [L_arith.Structure A]

instance : ORingStructure (OrderedCarrier A) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  lt := (· < ·)

variable [Fact (A ⊨ PA)]

omit [Fact (A ⊨ PA)] in
theorem foundation_term_defined {ξ : Type*} {n : Nat}
    (term : ArithmeticSemiterm ξ n) (free : ξ → OrderedCarrier A) :
    FiniteDefinableFunction L_arith A
      (fun args : Fin n → A => (term.val (fun i => ⟨args i⟩) free).raw) := by
  induction term with
  | bvar i => exact .proj i
  | fvar i => exact .const (free i).raw
  | func f values ih =>
    cases f with
    | zero => exact .const (zeroA A)
    | one => exact .const (ofNatA A 1)
    | add => exact definable_add.app₂ (ih 0) (ih 1)
    | mul => exact definable_mul.app₂ (ih 0) (ih 1)

omit [Fact (A ⊨ PA)] in
theorem foundation_atom_defined {ξ : Type*} {n : Nat} (rel : Language.ORing.Rel 2)
    (terms : Fin 2 → ArithmeticSemiterm ξ n) (free : ξ → OrderedCarrier A) :
    FiniteDefinable L_arith A
      (fun args : Fin n → A => (Semiformula.rel rel terms).Eval (fun i => ⟨args i⟩) free) := by
  cases rel with
  | eq =>
    apply FiniteDefinable.equiv _ ((foundation_term_defined (terms 0) free).eq
      (foundation_term_defined (terms 1) free))
    intro args
    exact ⟨congrArg raw,eq_of_raw_eq⟩
  | lt =>
    exact FiniteDefinable.app₂ definable_lt
      (foundation_term_defined (terms 0) free) (foundation_term_defined (terms 1) free)

omit [Fact (A ⊨ PA)] in
theorem foundation_formula_defined {ξ : Type*} {n : Nat}
    (formula : ArithmeticSemiformula ξ n) (free : ξ → OrderedCarrier A) :
    FiniteDefinable L_arith A
      (fun args : Fin n → A => formula.Eval (fun i => ⟨args i⟩) free) := by
  induction formula using Semiformula.rec' with
  | hverum => exact .const True
  | hfalsum => exact .const False
  | hrel rel terms =>
    rename_i arity
    match arity,rel with
    | 2,rel => exact foundation_atom_defined rel terms free
  | hnrel rel terms =>
    rename_i arity
    match arity,rel with
    | 2,rel => exact (foundation_atom_defined rel terms free).not
  | hand p q hp hq => exact hp.and hq
  | hor p q hp hq => exact hp.or hq
  | hall p ih =>
    rename_i n
    let perm : Fin (n+1) → Fin (n+1) := Fin.cases (Fin.last n) Fin.castSucc
    have body : FiniteDefinable L_arith A (fun args : Fin (n+1) → A =>
        p.Eval ((⟨args (Fin.last n)⟩ : OrderedCarrier A) :>
          (fun i => ⟨(Fin.init args) i⟩)) free) := by
      apply FiniteDefinable.equiv _ (FiniteDefinable.reindex perm ih)
      intro args
      have env : ((⟨args (Fin.last n)⟩ : OrderedCarrier A) :>
          (fun i => ⟨(Fin.init args) i⟩)) = fun i => ⟨args (perm i)⟩ := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [env]
      rfl
    apply FiniteDefinable.equiv _ (FiniteDefinable.all
      (R := fun args value => p.Eval ((⟨value⟩ : OrderedCarrier A) :> (fun i => ⟨args i⟩)) free) body)
    intro args
    change (∀ x : OrderedCarrier A, _) ↔ ∀ x : A, _
    exact ⟨fun h x => h ⟨x⟩,fun h ⟨x⟩ => h x⟩
  | hexs p ih =>
    rename_i n
    let perm : Fin (n+1) → Fin (n+1) := Fin.cases (Fin.last n) Fin.castSucc
    have body : FiniteDefinable L_arith A (fun args : Fin (n+1) → A =>
        p.Eval ((⟨args (Fin.last n)⟩ : OrderedCarrier A) :>
          (fun i => ⟨(Fin.init args) i⟩)) free) := by
      apply FiniteDefinable.equiv _ (FiniteDefinable.reindex perm ih)
      intro args
      have env : ((⟨args (Fin.last n)⟩ : OrderedCarrier A) :>
          (fun i => ⟨(Fin.init args) i⟩)) = fun i => ⟨args (perm i)⟩ := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [env]
      rfl
    apply FiniteDefinable.equiv _ (FiniteDefinable.ex
      (R := fun args value => p.Eval ((⟨value⟩ : OrderedCarrier A) :> (fun i => ⟨args i⟩)) free) body)
    intro args
    change (∃ x : OrderedCarrier A, _) ↔ ∃ x : A, _
    exact ⟨fun ⟨⟨x⟩,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨⟨x⟩,h⟩⟩

theorem foundation_peanoMinus : (OrderedCarrier A)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  refine ⟨?_⟩
  intro sentence member
  cases member <;> simp [models_iff,Semiformula.eval_bexsLTSucc]
  case equal sentence member =>
    exact Theory.models (T := 𝗘𝗤 ℒₒᵣ) (OrderedCarrier A) member
  case addAssoc => exact fun _ _ _ => add_assoc _ _ _
  case addComm => exact fun _ _ => add_comm _ _
  case addEqOfLt =>
    intro x y bound
    obtain ⟨d,hd⟩ := (lt_iff_exists_add_one x y).mp bound
    refine ⟨d+1,?_,?_⟩
    · apply lt_of_le_of_lt _ (lt_add_of_pos_right y zero_lt_one)
      rw [hd,add_assoc]
      exact le_add_self
    · rw [hd]
      exact (add_assoc _ _ _).symm
  case oneLeOfZeroLt =>
    intro x positive
    have bound : (1 : OrderedCarrier A) ≤ x := by
      simpa only [zero_add] using (add_one_le_iff 0 x).mpr positive
    exact bound
  case mulAssoc => exact fun _ _ _ => mul_assoc _ _ _
  case mulComm => exact fun _ _ => mul_comm _ _
  case mulLtMul => intro x y z bound positive; exact mul_lt_mul_of_pos_right bound positive
  case distr => exact fun _ _ _ => mul_add _ _ _
  case ltTrans => exact fun _ _ _ => lt_trans
  case ltTri => exact fun _ _ => lt_trichotomy _ _

theorem foundation_paModel : (OrderedCarrier A)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  refine ⟨?_⟩
  intro sentence member
  rcases member with basic | ⟨formula,_,rfl⟩
  · let : (OrderedCarrier A)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := foundation_peanoMinus
    exact Theory.models (T := 𝗣𝗔⁻) (OrderedCarrier A) basic
  · simp only [models_iff,Semiformula.eval_univCl]
    simp only [succInd,Semiformula.Evalf]
    simp
    intro free zero step
    have dp : Definable1 A (fun x => formula.Eval ![(⟨x⟩ : OrderedCarrier A)] free) := by
      simpa only [Fin.eq_zero,Matrix.vec_single_eq_const] using foundation_formula_defined formula free
    exact definableInduction (P := fun x => formula.Eval ![x] free) dp zero step

end OpenTuring.Arithmetic.Model.OrderedCarrier
