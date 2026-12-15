module
public import OpenTuring.Logic.Membership.ArithmeticTranslation.Syntax

/-! Correctness of the uniform arithmetic translation. The operation reading
is independent of NF, ZF, and the interpretation's natural-number domain. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.ArithmeticTranslation
open UncheckedSetFormula
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic
variable {V : Type u} {E : V → V → Prop} [PAStructure V]

def Guarded (domain : V → Prop) : PAFormula → (Nat → V) → Prop
  | .bot, _ => False
  | .eq a b, values => PATerm.evalIn values a = PATerm.evalIn values b
  | .and p q, values => Guarded domain p values ∧ Guarded domain q values
  | .or p q, values => Guarded domain p values ∨ Guarded domain q values
  | .imp p q, values => Guarded domain p values → Guarded domain q values
  | .all x p, values => ∀ a, domain a → Guarded domain p (Function.update values x a)
  | .ex x p, values => ∃ a, domain a ∧ Guarded domain p (Function.update values x a)

structure Reads (ops : Templates k) (E : V → V → Prop)
    (parameters : Fin k → V) (domain : V → Prop) : Prop where
  domain : ∀ d ps (env : Nat → V) default x,
    (∀ i, ps i < d) → x < d → (∀ i, env (ps i) = parameters i) →
    (holds E (ops.domain ps x) d env default ↔ domain (env x))
  zero : ∀ d ps (env : Nat → V) default x,
    (∀ i, ps i < d) → x < d → (∀ i, env (ps i) = parameters i) →
    (holds E (ops.zero ps x) d env default ↔ PAStructure.zero = env x)
  succ : ∀ d ps (env : Nat → V) default x y,
    (∀ i, ps i < d) → x < d → y < d → (∀ i, env (ps i) = parameters i) →
    (holds E (ops.succ ps x y) d env default ↔ PAStructure.succ (env x) = env y)
  add : ∀ d ps (env : Nat → V) default x y z,
    (∀ i, ps i < d) → x < d → y < d → z < d → (∀ i, env (ps i) = parameters i) →
    (holds E (ops.add ps x y z) d env default ↔ PAStructure.add (env x) (env y) = env z)
  mul : ∀ d ps (env : Nat → V) default x y z,
    (∀ i, ps i < d) → x < d → y < d → z < d → (∀ i, env (ps i) = parameters i) →
    (holds E (ops.mul ps x y z) d env default ↔ PAStructure.mul (env x) (env y) = env z)

namespace Reads
variable {ops : Templates k} {parameters : Fin k → V} {domain : V → Prop}
variable (reading : Reads ops E parameters domain)
include reading

theorem term (t : PATerm) {d out : Nat} (ps : Fin k → Nat)
    (params : ∀ i, ps i < d) (vars : Nat → Nat)
    (variables : ∀ i, t.hasVar i = true → vars i < d) (output : out < d)
    (env values : Nat → V) (default : V)
    (parameterValues : ∀ i, env (ps i) = parameters i)
    (variableValues : ∀ i, t.hasVar i = true → env (vars i) = values i) :
    holds E (ops.term ps vars t out) d env default ↔ PATerm.evalIn values t = env out := by
  induction t generalizing d out env with
  | var i =>
    exact (holds_eq E d (vars i) out env default
      (variables i (by simp [PATerm.hasVar])) output).trans
      (Iff.of_eq (congrArg (· = env out) (variableValues i (by simp [PATerm.hasVar]))))
  | zero => exact reading.zero d ps env default out params output parameterValues
  | succ t ih =>
    have pp : ∀ i, ps i < d+1 := fun i => Nat.lt_succ_of_lt (params i)
    have vv : ∀ i, t.hasVar i = true → vars i < d+1 :=
      fun i hi => Nat.lt_succ_of_lt (variables i hi)
    have every (x : V) :
        holds E (ops.term ps vars t d) (d+1) (Store.set env d x) default ∧
          holds E (ops.succ ps d out) (d+1) (Store.set env d x) default ↔
        PATerm.evalIn values t = x ∧ PAStructure.succ x = env out := by
      have pm : ∀ i, Store.set env d x (ps i) = parameters i := fun i =>
        (Store.get_set_other _ _ _ _ (Nat.ne_of_lt (params i))).trans (parameterValues i)
      have vm : ∀ i, t.hasVar i = true → Store.set env d x (vars i) = values i := fun i hi =>
        (Store.get_set_other _ _ _ _ (Nat.ne_of_lt (variables i hi))).trans (variableValues i hi)
      simpa only [Store.get_set, Store.get_set_other _ _ _ _ (Nat.ne_of_lt output)] using
        and_congr (ih pp vv (Nat.lt_succ_self d) (Store.set env d x) pm vm)
          (reading.succ (d+1) ps (Store.set env d x) default d out pp
            (Nat.lt_succ_self d) (Nat.lt_succ_of_lt output) pm)
    simp only [Templates.term, holds_someSet, holds_both]
    exact (exists_congr every).trans
      ⟨fun ⟨x,same,property⟩ => (congrArg PAStructure.succ same).trans property, fun property => ⟨_,rfl,property⟩⟩
  | add a b ha hb | mul a b ha hb =>
    have va : ∀ i, a.hasVar i = true → vars i < d := fun i hi =>
      variables i (by simp [PATerm.hasVar,hi])
    have vb : ∀ i, b.hasVar i = true → vars i < d := fun i hi =>
      variables i (by simp [PATerm.hasVar,hi])
    have am : ∀ i, a.hasVar i = true → env (vars i) = values i := fun i hi =>
      variableValues i (by simp [PATerm.hasVar,hi])
    have bm : ∀ i, b.hasVar i = true → env (vars i) = values i := fun i hi =>
      variableValues i (by simp [PATerm.hasVar,hi])
    have pp : ∀ i, ps i < d+2 := fun i => by have := params i; omega
    have atOld (x y : V) {i : Nat} (hi : i < d) :
        Store.set (Store.set env d x) (d+1) y i = env i := by
      rw [Store.get_set_other _ _ _ _ (by omega),Store.get_set_other _ _ _ _ (by omega)]
    have inputLeft (x y : V) := ha pp (fun i hi => by have := va i hi; omega)
      (show d < d+2 by omega) (Store.set (Store.set env d x) (d+1) y)
      (fun i => (atOld x y (params i)).trans (parameterValues i))
      (fun i hi => (atOld x y (va i hi)).trans (am i hi))
    have inputRight (x y : V) := hb pp (fun i hi => by have := vb i hi; omega)
      (show d+1 < d+2 by omega) (Store.set (Store.set env d x) (d+1) y)
      (fun i => (atOld x y (params i)).trans (parameterValues i))
      (fun i hi => (atOld x y (vb i hi)).trans (bm i hi))
    first
    | have operation (x y : V) := reading.add (d+2) ps (Store.set (Store.set env d x) (d+1) y)
        default d (d+1) out pp (by omega) (by omega) (by omega)
        (fun i => (atOld x y (params i)).trans (parameterValues i))
      simp only [Templates.term, holds_someSet, holds_both]
      refine Iff.trans (b := ∃ x y : V, PATerm.evalIn values a = x ∧
        PATerm.evalIn values b = y ∧ PAStructure.add x y = env out)
        (exists_congr fun x => exists_congr fun y => ?_) ?_
      · simpa only [Store.get_set,Store.get_set_other _ _ _ _ (show d ≠ d+1 by omega),
          atOld x y output] using and_congr (inputLeft x y)
            (and_congr (inputRight x y) (operation x y))
      · constructor
        · rintro ⟨x,y,hx,hy,result⟩
          rw [← hx,← hy] at result
          exact result
        · intro result
          exact ⟨_,_,rfl,rfl,result⟩
    | have operation (x y : V) := reading.mul (d+2) ps (Store.set (Store.set env d x) (d+1) y)
        default d (d+1) out pp (by omega) (by omega) (by omega)
        (fun i => (atOld x y (params i)).trans (parameterValues i))
      simp only [Templates.term, holds_someSet, holds_both]
      refine Iff.trans (b := ∃ x y : V, PATerm.evalIn values a = x ∧
        PATerm.evalIn values b = y ∧ PAStructure.mul x y = env out)
        (exists_congr fun x => exists_congr fun y => ?_) ?_
      · simpa only [Store.get_set,Store.get_set_other _ _ _ _ (show d ≠ d+1 by omega),
          atOld x y output] using and_congr (inputLeft x y)
            (and_congr (inputRight x y) (operation x y))
      · constructor
        · rintro ⟨x,y,hx,hy,result⟩
          rw [← hx,← hy] at result
          exact result
        · intro result
          exact ⟨_,_,rfl,rfl,result⟩

theorem formula (p : PAFormula) {d : Nat} (ps : Fin k → Nat)
    (params : ∀ i, ps i < d) (vars : Nat → Nat)
    (variables : ∀ i, p.hasFree i = true → vars i < d)
    (env values : Nat → V) (default : V)
    (parameterValues : ∀ i, env (ps i) = parameters i)
    (variableValues : ∀ i, p.hasFree i = true → env (vars i) = values i) :
    holds E (ops.formula ps vars p) d env default ↔ Guarded domain p values := by
  induction p generalizing d vars env values with
  | bot => rfl
  | eq a b =>
    have va : ∀ i, a.hasVar i = true → vars i < d := fun i hi =>
      variables i (by simp [PAFormula.hasFree,hi])
    have vb : ∀ i, b.hasVar i = true → vars i < d := fun i hi =>
      variables i (by simp [PAFormula.hasFree,hi])
    have am : ∀ i, a.hasVar i = true → env (vars i) = values i := fun i hi =>
      variableValues i (by simp [PAFormula.hasFree,hi])
    have bm : ∀ i, b.hasVar i = true → env (vars i) = values i := fun i hi =>
      variableValues i (by simp [PAFormula.hasFree,hi])
    have pp : ∀ i, ps i < d+2 := fun i => by have := params i; omega
    have atOld (x y : V) {i : Nat} (hi : i < d) :
        Store.set (Store.set env d x) (d+1) y i = env i := by
      rw [Store.get_set_other _ _ _ _ (by omega),Store.get_set_other _ _ _ _ (by omega)]
    have inputLeft (x y : V) := reading.term a ps pp vars
      (fun i hi => by have := va i hi; omega) (show d < d+2 by omega)
      (Store.set (Store.set env d x) (d+1) y) values default
      (fun i => (atOld x y (params i)).trans (parameterValues i))
      (fun i hi => (atOld x y (va i hi)).trans (am i hi))
    have inputRight (x y : V) := reading.term b ps pp vars
      (fun i hi => by have := vb i hi; omega) (show d+1 < d+2 by omega)
      (Store.set (Store.set env d x) (d+1) y) values default
      (fun i => (atOld x y (params i)).trans (parameterValues i))
      (fun i hi => (atOld x y (vb i hi)).trans (bm i hi))
    simp only [Templates.formula,holds_someSet,holds_both]
    refine Iff.trans (b := ∃ x y : V, PATerm.evalIn values a = x ∧
      PATerm.evalIn values b = y ∧ x = y) (exists_congr fun x => exists_congr fun y => ?_) ?_
    · simpa only [Store.get_set,Store.get_set_other _ _ _ _ (show d ≠ d+1 by omega)] using
        and_congr (inputLeft x y) (and_congr (inputRight x y)
          (holds_eq E (d+2) d (d+1) (Store.set (Store.set env d x) (d+1) y)
            default (by omega) (by omega)))
    · exact ⟨fun ⟨x,y,hx,hy,same⟩ => hx.trans (same.trans hy.symm),
        fun same => ⟨_,_,rfl,rfl,same⟩⟩
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    have left := hp params vars
      (fun i hi => variables i (by simp [PAFormula.hasFree,hi])) env values parameterValues
      (fun i hi => variableValues i (by simp [PAFormula.hasFree,hi]))
    have right := hq params vars
      (fun i hi => variables i (by simp [PAFormula.hasFree,hi])) env values parameterValues
      (fun i hi => variableValues i (by simp [PAFormula.hasFree,hi]))
    first
    | exact and_congr left right
    | exact or_congr left right
    | exact imp_congr left right
  | all name p ih | ex name p ih =>
    have pp : ∀ i, ps i < d+1 := fun i => Nat.lt_succ_of_lt (params i)
    have vv : ∀ i, p.hasFree i = true → Function.update vars name d i < d+1 := by
      intro i hi
      by_cases same : i = name
      · subst i
        simp
      · rw [Function.update_of_ne same]
        have before := variables i (by simp [PAFormula.hasFree,Ne.symm same,hi])
        omega
    have parameterMatch (x : V) : ∀ i, Store.set env d x (ps i) = parameters i := fun i =>
      (Store.get_set_other _ _ _ _ (Nat.ne_of_lt (params i))).trans (parameterValues i)
    have variableMatch (x : V) : ∀ i, p.hasFree i = true →
        Store.set env d x (Function.update vars name d i) = Function.update values name x i := by
      intro i hi
      by_cases same : i = name
      · subst i
        simp
      · have before := variables i (by simp [PAFormula.hasFree,Ne.symm same,hi])
        rw [Function.update_of_ne same,Function.update_of_ne same,
          Store.get_set_other _ _ _ _ (Nat.ne_of_lt before)]
        exact variableValues i (by simp [PAFormula.hasFree,Ne.symm same,hi])
    have body (x : V) := ih pp (Function.update vars name d) vv (Store.set env d x)
      (Function.update values name x) (parameterMatch x) (variableMatch x)
    have member (x : V) : holds E (ops.domain ps d) (d+1) (Store.set env d x) default ↔ domain x := by
      simpa only [Store.get_set] using
        reading.domain (d+1) ps (Store.set env d x) default d pp
          (Nat.lt_succ_self d) (parameterMatch x)
    first
    | simp only [Templates.formula,holds_every,holds_implies,Guarded]
      exact forall_congr' fun x => imp_congr (member x) (body x)
    | simp only [Templates.formula,holds_someSet,holds_both,Guarded]
      exact exists_congr fun x => and_congr (member x) (body x)

end Reads
end OpenTuring.Logic.Membership.ArithmeticTranslation
