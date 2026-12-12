module

public import Turing.SetTheory.Membership.Formulas
public import Turing.Logic.SetScope
public import Turing.Arithmetic.Model.Curried

open Turing.Logic.Membership

/-! Interpret formulas of the model-theoretic PA language in a membership
structure whose internal natural numbers and operations are given. -/

@[expose] public section

namespace Turing.SetTheory.Arithmetic

open _root_.FirstOrder _root_.FirstOrder.Language Turing.Arithmetic.Model
open Turing.SetTheory.Arithmetic

/-- A presentation of the natural numbers of a membership model, with the
graphs of the specified set recursions and the von Neumann order. -/
structure OmegaPresentation (A : Type) [L_arith.Structure A]
    (E : V → V → Prop) where
  val : A → V
  injective : Function.Injective val
  naturals : ∀ v, NatObject E v ↔ ∃ x, val x = v
  zero : ∀ v, Turing.SetTheory.Arithmetic.Empty E v ↔ v = val (zeroA A)
  succ : ∀ a v, Succ E (val a) v ↔ v = val (succA A a)
  add : ∀ a b v, Turing.SetTheory.Arithmetic.Add E (val a) (val b) v ↔ v = val (addA A a b)
  mul : ∀ a b v, Turing.SetTheory.Arithmetic.Mul E (val a) (val b) v ↔ v = val (mulA A a b)
  members : ∀ v a, E v (val a) ↔ ∃ i, val i = v ∧ ltA A i a

namespace OmegaPresentation
open ScopedFormula
open UncheckedSetFormula (eval_levels)

def level {n : Nat} (i : Fin n) := n - (i.val + 1)
theorem lt_depth {n : Nat} (i : Fin n) : level i < n := by unfold level; omega
private theorem lookup {n : Nat} (i : Fin n) : n - (level i + 1) = i := by unfold level; omega


def emptyF {n : Nat} (a : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.empty (level a) n,
    UncheckedSetFormula.scope_empty (lt_depth a)⟩

@[simp] theorem holds_emptyF {V : Type u} {E : V → V → Prop} {s : Nat → V} (a : Fin n) :
    eval E (emptyF a).formula s ↔ Turing.SetTheory.Arithmetic.Empty E (s a) := by
  refine (eval_levels (d := n) (default := s 0) (UncheckedSetFormula.empty (level a)) (emptyF a).bound).trans ?_
  rw [UncheckedSetFormula.holds_empty (lt_depth a)]
  simp only [lookup]

def succF {n : Nat} (a b : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.successor (level a) (level b) n,
    UncheckedSetFormula.scope_successor (lt_depth a) (lt_depth b)⟩

@[simp] theorem holds_succF {V : Type u} {E : V → V → Prop} {s : Nat → V} (a b : Fin n) :
    eval E (succF a b).formula s ↔ Turing.SetTheory.Arithmetic.Succ E (s a) (s b) := by
  refine (eval_levels (d := n) (default := s 0) (UncheckedSetFormula.successor (level a) (level b)) (succF a b).bound).trans ?_
  rw [UncheckedSetFormula.holds_successor (lt_depth a) (lt_depth b)]
  simp only [lookup]

def natF {n : Nat} (a : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.natObject (level a) n,
    UncheckedSetFormula.scope_natObject (lt_depth a)⟩

@[simp] theorem holds_natF {V : Type u} {E : V → V → Prop} {s : Nat → V} (a : Fin n) :
    eval E (natF a).formula s ↔ Turing.SetTheory.Arithmetic.NatObject E (s a) := by
  refine (eval_levels (d := n) (default := s 0) (UncheckedSetFormula.natObject (level a)) (natF a).bound).trans ?_
  rw [UncheckedSetFormula.holds_natObject (lt_depth a)]
  simp only [lookup]

def addF {n : Nat} (a b c : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.addition (level a) (level b) (level c) n,
    UncheckedSetFormula.scope_addition (lt_depth a) (lt_depth b) (lt_depth c)⟩

@[simp] theorem holds_addF {V : Type u} {E : V → V → Prop} {s : Nat → V} (a b c : Fin n) :
    eval E (addF a b c).formula s ↔ Turing.SetTheory.Arithmetic.Add E (s a) (s b) (s c) := by
  refine (eval_levels (d := n) (default := s 0) (UncheckedSetFormula.addition (level a) (level b) (level c)) (addF a b c).bound).trans ?_
  rw [UncheckedSetFormula.holds_addition (lt_depth a) (lt_depth b) (lt_depth c)]
  simp only [lookup]

def mulF {n : Nat} (a b c : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.multiplication (level a) (level b) (level c) n,
    UncheckedSetFormula.scope_multiplication (lt_depth a) (lt_depth b) (lt_depth c)⟩

@[simp] theorem holds_mulF {V : Type u} {E : V → V → Prop} {s : Nat → V} (a b c : Fin n) :
    eval E (mulF a b c).formula s ↔ Turing.SetTheory.Arithmetic.Mul E (s a) (s b) (s c) := by
  refine (eval_levels (d := n) (default := s 0) (UncheckedSetFormula.multiplication (level a) (level b) (level c)) (mulF a b c).bound).trans ?_
  rw [UncheckedSetFormula.holds_multiplication (lt_depth a) (lt_depth b) (lt_depth c)]
  simp only [lookup]

def termGraph {α : Type} : {n : Nat} → (α → Fin n) → Fin n → L_arith.Term α → ScopedFormula n
  | _, ρ, y, .var x => eqAt y (ρ x)
  | _, _, y, .func .zero _ => emptyF y
  | _, ρ, y, .func .succ ts => ex (both (termGraph (fun i => (ρ i).succ) 0 (ts 0)) (succF 0 y.succ))
  | _, ρ, y, .func .add ts => ex (ex (both (termGraph (fun i => (ρ i).succ.succ) 1 (ts 0))
      (both (termGraph (fun i => (ρ i).succ.succ) 0 (ts 1)) (addF 1 0 y.succ.succ))))
  | _, ρ, y, .func .mul ts => ex (ex (both (termGraph (fun i => (ρ i).succ.succ) 1 (ts 0))
      (both (termGraph (fun i => (ρ i).succ.succ) 0 (ts 1)) (mulF 1 0 y.succ.succ))))

variable {A : Type} [L_arith.Structure A] {V : Type u} {E : V → V → Prop}
variable (I : OmegaPresentation A E)

theorem termGraph_correct {α : Type} (t : L_arith.Term α) (v : α → A)
    {n : Nat} (ρ : α → Fin n) (y : Fin n) (s : Nat → V)
    (hv : ∀ i, s (ρ i) = I.val (v i)) :
    Turing.Logic.Membership.eval E (termGraph ρ y t).formula s ↔ s y = I.val (t.realize v) := by
  induction t generalizing n s with
  | var i => simp [termGraph,hv]
  | func f ts ih =>
    cases f with
    | zero =>
      rw [termGraph,holds_emptyF,I.zero]
      have hz : Term.realize v (.func (L := L_arith) ArithFunc.zero ts) = zeroA A :=
        congrArg (Structure.funMap (L := L_arith) ArithFunc.zero) (Subsingleton.elim _ _)
      rw [hz]
    | succ =>
      simp only [termGraph,eval_formula_ex,eval_formula_both,holds_succF]
      have sub (w : V) := ih 0 (fun i => (ρ i).succ) 0 (pushValue s w) hv
      simp only [sub, Fin.val_zero, pushValue, Fin.val_succ]
      have e : (fun i => (ts i).realize v) = ![(ts 0).realize v] := by
        funext i; rw [Subsingleton.elim i (0 : Fin 1)]; rfl
      simp [I.succ, Term.realize,succA,e]
    | add | mul =>
      simp only [termGraph,eval_formula_ex,eval_formula_both,holds_addF,holds_mulF]
      have sub0 (w x : V) := ih 0 (fun i => (ρ i).succ.succ) 1
        (pushValue (pushValue s w) x) hv
      have sub1 (w x : V) := ih 1 (fun i => (ρ i).succ.succ) 0
        (pushValue (pushValue s w) x) hv
      simp only [sub0,sub1,Fin.val_zero,Fin.val_one,Fin.val_succ,pushValue]
      have e : (fun i => (ts i).realize v) = ![(ts 0).realize v,(ts 1).realize v] := by
        funext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
      simp [I.add,I.mul,Term.realize,addA,mulA,e]

def formulaGraph : {k n : Nat} → (Fin k → Fin n) → L_arith.BoundedFormula _root_.Empty k → ScopedFormula n
  | _, _, _, .falsum => falsity
  | _, _, _, .rel r _ => _root_.Empty.elim r
  | _, _, ρ, .equal t u => ex (both (termGraph (Sum.elim _root_.Empty.elim (fun i => (ρ i).succ)) 0 t)
      (termGraph (Sum.elim _root_.Empty.elim (fun i => (ρ i).succ)) 0 u))
  | _, _, ρ, .imp p q => implies (formulaGraph ρ p) (formulaGraph ρ q)
  | _, _, ρ, .all p => all (implies (natF 0) (formulaGraph (Fin.snoc (fun i => (ρ i).succ) 0) p))

theorem formulaGraph_correct {k : Nat} (p : L_arith.BoundedFormula _root_.Empty k)
    {n : Nat} (ρ : Fin k → Fin n) (v : Fin k → A) (s : Nat → V)
    (hv : ∀ i, s (ρ i) = I.val (v i)) : Turing.Logic.Membership.eval E (formulaGraph ρ p).formula s ↔ p.Realize default v := by
  induction p generalizing n s with
  | falsum => rfl
  | rel r => exact _root_.Empty.elim r
  | equal t u =>
    simp only [formulaGraph,eval_formula_ex,eval_formula_both,BoundedFormula.Realize]
    have vars (w : V) : ∀ j, pushValue s w ((Sum.elim _root_.Empty.elim (fun i => (ρ i).succ) j) : Fin _) =
        I.val (Sum.elim default v j) := by
      rintro (j|j)
      · exact _root_.Empty.elim j
      · exact hv j
    have ht (w : V) := I.termGraph_correct t _ _ 0 _ (vars w)
    have hu (w : V) := I.termGraph_correct u _ _ 0 _ (vars w)
    simp only [ht,hu,Fin.val_zero,pushValue]
    simp [I.injective.eq_iff]
  | imp p q ih jh => exact imp_congr (ih ρ v s hv) (jh ρ v s hv)
  | @all k p ih =>
    simp only [formulaGraph,eval_formula_all,eval_formula_implies,holds_natF, Fin.val_zero,pushValue]
    change (∀ w, NatObject E w → _) ↔ ∀ x, p.Realize default (Fin.snoc v x)
    have env (x : A) : ∀ i, pushValue s (I.val x) ((Fin.snoc (α := fun _ => Fin (n+1)) (fun j => (ρ j).succ) 0) i) =
        I.val ((Fin.snoc (α := fun _ => A) v x) i) := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [pushValue]
      · simp [pushValue,hv]
    constructor
    · intro h x
      exact (ih _ _ _ (env x)).mp (h _ ((I.naturals _).mpr ⟨x,rfl⟩))
    · intro h w hw
      obtain ⟨x,rfl⟩ := (I.naturals _).mp hw
      exact (ih _ _ _ (env x)).mpr (h x)

/-- Lift a definable PA function graph to the finite-parameter set language. -/
theorem lift_definable {f : A → A} (df : DefinableFun1 A f) :
    Turing.SetTheory.Membership.PureBinary E (fun x y => ∃ a : A, I.val a = x ∧ I.val (f a) = y) := by
  obtain ⟨k,ps,p,hp⟩ := df
  have means (a b : A) :
      f a = b ↔ p.Realize default (Fin.snoc (Fin.snoc ps a) b) := by
    simpa only [Fin.append_snoc, Fin.append_right_eq_snoc, Fin.init_snoc, Fin.snoc_last,
      Matrix.cons_val_zero] using hp (Fin.snoc ![a] b)
  let base (i : Fin k) : Fin (k+2) := ⟨i.val+2,by omega⟩
  let ρ : Fin (k+2) → Fin (k+2) :=
    Fin.snoc (α := fun _ => Fin (k+2)) (Fin.snoc (α := fun _ => Fin (k+2)) base 0) 1
  let env : Nat → V := fun i => if h : i < k then I.val (ps ⟨i,h⟩) else I.val (zeroA A)
  refine Turing.SetTheory.Membership.PureBinary.of_scoped (both (natF 0) (both (natF 1) (formulaGraph ρ p))) env ?_
  intro x y
  simp only [eval_formula_both,holds_natF,Fin.val_zero,Fin.val_one,pushValue]
  have he (a b : A) : ∀ i, pushValue (pushValue env (I.val b)) (I.val a) (ρ i) =
          I.val ((Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A) ps a) b) i) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [ρ,pushValue]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [ρ,pushValue]
      · simp [ρ,base,pushValue,env]
  constructor
  · rintro ⟨hx,hy,h⟩
    obtain ⟨a,rfl⟩ := (I.naturals _).mp hx
    obtain ⟨b,rfl⟩ := (I.naturals _).mp hy
    have eq := (means a b).mpr ((I.formulaGraph_correct p ρ _ _ (he a b)).mp h)
    exact ⟨a,rfl,congrArg I.val eq⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨(I.naturals _).mpr ⟨_,rfl⟩,(I.naturals _).mpr ⟨_,rfl⟩,
      (I.formulaGraph_correct p ρ _ _ (he a (f a))).mpr ((means _ _).mp rfl)⟩

end OmegaPresentation
end Turing.SetTheory.Arithmetic
