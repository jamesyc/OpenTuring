module
public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.Tarski.Definability

@[expose] public section
namespace OpenTuring.FirstOrder.MembershipFragment

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
/-- First-order membership and equality formulas with `n` free variable slots. The head slot in an
existential body is the newly bound variable. -/
inductive Formula : Nat → Type where
  | mem {n} (i k : Fin n) : Formula n
  | eq {n} (i k : Fin n) : Formula n
  | bot {n} : Formula n
  | imp {n} (a b : Formula n) : Formula n
  | ex {n} (a : Formula (n + 1)) : Formula n

def Formula.eval {D : Type*} (E : D → D → Prop) :
    {n : Nat} → Formula n → (Fin n → D) → Prop
  | _, .mem i k, v => E (v i) (v k)
  | _, .eq i k, v => v i = v k
  | _, .bot, _ => False
  | _, .imp a b, v => a.eval E v → b.eval E v
  | _, .ex a, v => ∃ x, a.eval E (Fin.cases x v)

def Formula.negation {n : Nat} (p : Formula n) : Formula n := .imp p .bot

def Formula.conjunction {n : Nat} (p q : Formula n) : Formula n :=
  (Formula.imp p q.negation).negation

def Formula.universal {n : Nat} (p : Formula (n + 1)) : Formula n :=
  (Formula.ex p.negation).negation

@[simp] theorem Formula.eval_negation {D : Type*} (E : D → D → Prop) {n : Nat}
    (p : Formula n) (v : Fin n → D) : p.negation.eval E v ↔ ¬p.eval E v :=
  Iff.rfl

@[simp] theorem Formula.eval_conjunction {D : Type*} (E : D → D → Prop) {n : Nat}
    (p q : Formula n) (v : Fin n → D) :
    (p.conjunction q).eval E v ↔ p.eval E v ∧ q.eval E v := by
  classical
  simp [conjunction, eval]

@[simp] theorem Formula.eval_universal {D : Type*} (E : D → D → Prop) {n : Nat}
    (p : Formula (n + 1)) (v : Fin n → D) :
    p.universal.eval E v ↔ ∀ x, p.eval E (Fin.cases x v) := by
  classical
  simp [universal, eval]


def rename : {n m : Nat} → Formula n → (Fin n → Fin m) → Formula m
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .eq i j, f => .eq (f i) (f j)
  | _, _, .bot, _ => .bot
  | _, _, .imp p q, f => .imp (rename p f) (rename q f)
  | _, _, .ex p, f => .ex (rename p (Fin.cases 0 (Fin.succ ∘ f)))

private theorem bind_values {V : Type*} {n m : Nat} (x : V) (v : Fin m → V) (f : Fin n → Fin m) :
    Fin.cases x v ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x (v ∘ f) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem keep_values {V ξ : Type*} {m : Nat} (x : V) (v : Fin m → V) (f : ξ → Fin m) :
    Fin.cases x v ∘ (Fin.succ ∘ f) = v ∘ f := by
  funext i
  simp [Function.comp_def]

private theorem case_values {V : Type*} {n : Nat} (x : V) (v : Fin n → V) : Fin.cases x v = x :> v := by
  funext i
  cases i using Fin.cases <;> simp

theorem rename_eval {V : Type*} (E : V → V → Prop) {n m : Nat} (φ : Formula n) (f : Fin n → Fin m)
    (v : Fin m → V) : (rename φ f).eval E v ↔ φ.eval E (v ∘ f) := by
  induction φ generalizing m with
  | mem | eq | bot => rfl
  | imp _ _ hp hq => exact (hp f v).imp (hq f v)
  | ex p ih =>
    simp only [rename, Formula.eval]
    exact exists_congr fun x => by
      simpa only [bind_values] using ih (Fin.cases 0 (Fin.succ ∘ f)) (Fin.cases x v)

def slot {ξ : Type*} {n m : Nat} (bound : Fin n → Fin m) (free : ξ → Fin m) : SetTheorySemiterm ξ n → Fin m
  | .bvar i => bound i
  | .fvar x => free x
  | .func e _ => nomatch e

/-- Use the membership and equality atoms of the finite formula language.
Bound and free variables share the explicitly supplied parameter vector. -/
def lower {ξ : Type*} : {n m : Nat} → SetTheorySemiformula ξ n → (Fin n → Fin m) → (ξ → Fin m) → Formula m
  | _, _, .verum, _, _ => (.bot : Formula _).negation
  | _, _, .falsum, _, _ => .bot
  | _, _, .rel .mem t, b, f => .mem (slot b f (t 0)) (slot b f (t 1))
  | _, _, .rel .eq t, b, f => .eq (slot b f (t 0)) (slot b f (t 1))
  | _, _, .nrel .mem t, b, f => (Formula.mem (slot b f (t 0)) (slot b f (t 1))).negation
  | _, _, .nrel .eq t, b, f => (Formula.eq (slot b f (t 0)) (slot b f (t 1))).negation
  | _, _, .and p q, b, f => (lower p b f).conjunction (lower q b f)
  | _, _, .or p q, b, f => .imp (lower p b f).negation (lower q b f)
  | _, _, .all p, b, f => (lower p (Fin.cases 0 (Fin.succ ∘ b)) (Fin.succ ∘ f)).universal
  | _, _, .exs p, b, f => .ex (lower p (Fin.cases 0 (Fin.succ ∘ b)) (Fin.succ ∘ f))

variable {V : Type*} [SetStructure V]
local notation "E" => (fun (x y : V) => x ∈ y)

private theorem slot_eval {ξ : Type*} {n m : Nat} (b : Fin n → Fin m) (f : ξ → Fin m) (v : Fin m → V)
    (t : SetTheorySemiterm ξ n) : v (slot b f t) = t.val (v ∘ b) (v ∘ f) := by
  cases t with
  | bvar | fvar => rfl
  | func e _ => exact nomatch e

theorem lower_eval {ξ : Type*} {n m : Nat} (φ : SetTheorySemiformula ξ n) (b : Fin n → Fin m)
    (f : ξ → Fin m) (v : Fin m → V) : (lower φ b f).eval E v ↔ φ.Eval (v ∘ b) (v ∘ f) := by
  classical
  induction φ using Semiformula.rec' generalizing m with
  | hverum => simp [lower, Formula.eval]
  | hfalsum => rfl
  | hrel r t => cases r <;> simp only [lower, Formula.eval, Semiformula.eval_rel, slot_eval] <;> rfl
  | hnrel r t =>
    cases r <;> simp only [lower, Formula.eval_negation, Formula.eval, Semiformula.eval_nrel, slot_eval] <;> rfl
  | hand p q hp hq => simp [lower, hp b f v, hq b f v]
  | hor p q hp hq =>
    simp only [lower, Formula.eval, Formula.eval_negation, hp b f v, hq b f v,
      LogicalConnective.HomClass.map_or]
    by_cases yes : p.Eval (v ∘ b) (v ∘ f) <;> simp [yes]
  | hall p hp =>
    simp only [lower, Formula.eval_universal, Semiformula.eval_all]
    exact forall_congr' fun x => by
      have step := hp (Fin.cases 0 (Fin.succ ∘ b)) (Fin.succ ∘ f) (Fin.cases x v)
      rw [bind_values x v b, keep_values x v f, case_values x (v ∘ b)] at step
      exact step
  | hexs p hp =>
    simp only [lower, Formula.eval, Semiformula.eval_ex]
    exact exists_congr fun x => by
      have step := hp (Fin.cases 0 (Fin.succ ∘ b)) (Fin.succ ∘ f) (Fin.cases x v)
      rw [bind_values x v b, keep_values x v f, case_values x (v ∘ b)] at step
      exact step

theorem closed_eval [Nonempty V] (σ : SetTheorySentence) :
    (lower σ id Empty.elim).eval E (![] : Fin 0 → V) ↔ V↓[ℒₛₑₜ] ⊧ σ := by
  simpa only [models_iff, Semiformula.Realize, Function.comp_id, Empty.eq_elim] using
    lower_eval (V := V) σ id Empty.elim (![] : Fin 0 → V)

def attach {n k : Nat} (head : Fin n → V) (tail : Fin k → V) : Fin (k + n) → V :=
  Fin.append head tail ∘ Fin.cast (Nat.add_comm k n)

omit [SetStructure V] in
theorem attach_cons {n k : Nat} (x : V) (head : Fin n → V) (tail : Fin k → V) :
    attach (Fin.cases x head) tail = Fin.cases x (attach head tail) := by
  change Fin.append (Fin.cons x head) tail ∘ _ = Fin.cons x (attach head tail)
  rw [Fin.append_cons]
  unfold attach
  funext i
  cases i using Fin.cases <;> rfl

omit [SetStructure V] in
theorem attach_empty {k : Nat} (tail : Fin k → V) (head : Fin 0 → V) : attach head tail = tail := by
  unfold attach
  rw [Fin.append_left_nil _ _ rfl]
  rfl

/-- Only the free variables appearing in the formula need slots. This
allows arbitrary names, including parameters from the model itself. -/
theorem with_parameters [Nonempty V] {n : Nat} (φ : SetTheorySemiformula V n) :
    ∃ (k : Nat) (body : Formula (k + n)) (params : Fin k → V), ∀ v : Fin n → V,
      body.eval E (attach v params) ↔ φ.Eval v id := by
  classical
  letI : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  let k := φ.fvarList.length + 1
  let params (i : Fin k) := φ.enumerateFVar i.val
  let slotBound (i : Fin n) : Fin (k + n) := Fin.cast (Nat.add_comm n k) (i.castAdd k)
  let slotParam (i : Fin k) : Fin (k + n) := Fin.cast (Nat.add_comm n k) (i.natAdd n)
  let name (x : V) : Fin k := if h : φ.idxOfFVar x < k then ⟨φ.idxOfFVar x, h⟩ else Fin.last _
  refine ⟨k, lower φ slotBound (slotParam ∘ name), params, fun v => ?_⟩
  rw [lower_eval]
  have bound : attach v params ∘ slotBound = v := by
    funext i
    simp [attach, slotBound, Function.comp_def]
  rw [bound]
  apply Semiformula.eval_iff_of_funEqOn
  intro x used
  have inList := Semiformula.mem_fvarList_iff_fvar?.mpr used
  have index := List.idxOf_lt_length_iff.mpr inList
  have fits : φ.idxOfFVar x < k := index.trans (Nat.lt_succ_self _)
  have position (i : Fin k) : Fin.cast (Nat.add_comm k n) (slotParam i) = i.natAdd n := Fin.ext rfl
  change attach v params (slotParam (name x)) = x
  rw [attach, Function.comp_apply, position, Fin.append_right]
  simpa [name, fits, params] using Semiformula.enumerateFVar_idxOfFVar inList

/-- Turn a finite membership formula into the Foundation formula with
the same free slots. -/
def toFormula : {n : Nat} → Formula n → SetTheorySemisentence n
  | _, .mem x y => .rel .mem ![#x, #y]
  | _, .eq x y => .rel .eq ![#x, #y]
  | _, .bot => ⊥
  | _, .imp p q => toFormula p 🡒 toFormula q
  | _, .ex p => ∃¹ toFormula p

theorem toFormula_eval {n : Nat} (φ : Formula n) (v : Fin n → V) :
    (toFormula φ).Evalb v ↔ φ.eval E v := by
  induction φ with
  | mem | eq | bot => rfl
  | imp p q hp hq =>
    simp only [toFormula, Formula.eval, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, hp v, hq v]
  | ex p hp =>
    simp only [toFormula, Formula.eval, Semiformula.eval_ex, ← Semiformula.Evalb.eq_1, case_values, hp]

end OpenTuring.FirstOrder.MembershipFragment
