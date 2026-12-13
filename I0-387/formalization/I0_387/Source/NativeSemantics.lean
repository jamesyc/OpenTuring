module
public import I0_387.Source.CalculusConfig
public import OpenTuring.Encoding.Pairing.Cantor

@[expose] public section
open OpenTuring.Search.CounterExpressions
namespace I0_387.Source.NativeSemantics
open OpenTuring.Encoding.Pairing.Cantor

abbrev Formula := Named

/-- The fixed `TR=010` compiler reverses the two arguments when packing
a formula constructor. Candidate words and WFF stack cells keep their order. -/
def tagged (tag lhs rhs : Nat) : Nat := 4 * pair rhs lhs + tag

def imp (lhs rhs : Nat) : Nat := tagged 0 lhs rhs
def mem (lhs rhs : Nat) : Nat := tagged 1 lhs rhs
def all (label body : Nat) : Nat := tagged 2 label body
def equal (lhs rhs : Nat) : Nat := tagged 3 lhs rhs

def negation (p : Nat) : Nat := imp p 1
def existential (label body : Nat) : Nat := negation (all label (negation body))
def conjunction (a b : Nat) : Nat := negation (imp a (negation b))

def code : Formula → Nat
  | .truth => 0
  | .imp lhs rhs => imp (code lhs) (code rhs)
  | .mem lhs rhs => mem lhs rhs
  | .all label body => all label (code body)
  | .eq lhs rhs => equal lhs rhs

theorem code_native (f : Named) : code f = f.code nativeOps := by
  induction f <;> simp_all [code, Named.code, nativeOps, imp, mem, all, equal, tagged, taggedNat, pair]

theorem modelTag_nat (tag a b : Nat) :
    OpenTuring.Search.CounterExpressions.modelTag 4 tag a b = tagged tag a b := by
  simp [OpenTuring.Search.CounterExpressions.modelTag, tagged, OpenTuring.Internal.cantor_nat]

/-- The zero alias denotes truth. In every other constructor both decoded
formula operands are smaller than the original code. -/
def decode (n : Nat) : Formula :=
  if _h : n = 0 then .truth
  else
    let xy := unpair (n / 4)
    match n % 4 with
    | 0 => .imp (decode xy.2) (decode xy.1)
    | 1 => .mem xy.2 xy.1
    | 2 => .all xy.2 (decode xy.1)
    | _ => .eq xy.2 xy.1
termination_by n
decreasing_by
  all_goals
    have left := unpair_left_le (n / 4)
    have right := unpair_right_le (n / 4)
    omega

def Eval {V : Type} (E : V → V → Prop) (values : Nat → V) (n : Nat) : Prop :=
  (decode n).eval E values

private theorem split_tag {tag : Nat} (small : tag < 4) (a b : Nat) :
    unpair (tagged tag a b / 4) = (b, a) ∧ tagged tag a b % 4 = tag := by
  have div : tagged tag a b / 4 = pair b a := by unfold tagged; omega
  exact ⟨by rw [div, unpair_pair], by unfold tagged; omega⟩

theorem eval_zero {V : Type} (E : V → V → Prop) (values : Nat → V) : Eval E values 0 := by
  rw [Eval, decode]
  simp [Named.eval]

theorem eval_imp {V : Type} (E : V → V → Prop) (values : Nat → V) (a b : Nat) :
    Eval E values (imp a b) ↔ (Eval E values a → Eval E values b) := by
  have fields := split_tag (tag := 0) (by decide) a b
  by_cases zero : imp a b = 0
  · have left := left_le b a
    have right := right_le b a
    unfold imp tagged at zero
    have both : a = 0 ∧ b = 0 := by omega
    obtain ⟨rfl, rfl⟩ := both
    exact ⟨fun _ _ => eval_zero E values, fun _ => eval_zero E values⟩
  · unfold Eval
    rw [decode, dite_eq_right zero]
    simp only [imp, fields.1, fields.2, Named.eval]

theorem eval_mem {V : Type} (E : V → V → Prop) (values : Nat → V) (a b : Nat) :
    Eval E values (mem a b) ↔ E (values a) (values b) := by
  have fields := split_tag (tag := 1) (by decide) a b
  have positive : mem a b ≠ 0 := by unfold mem tagged; omega
  unfold Eval
  rw [decode, dite_eq_right positive]
  simp only [mem, fields.1, fields.2, Named.eval]

theorem eval_all {V : Type} (E : V → V → Prop) (values : Nat → V) (a b : Nat) :
    Eval E values (all a b) ↔ ∀ v, Eval E (put values a v) b := by
  have fields := split_tag (tag := 2) (by decide) a b
  have positive : all a b ≠ 0 := by unfold all tagged; omega
  unfold Eval
  rw [decode, dite_eq_right positive]
  simp only [all, fields.1, fields.2, Named.eval]

theorem eval_equal {V : Type} (E : V → V → Prop) (values : Nat → V) (a b : Nat) :
    Eval E values (equal a b) ↔ values a = values b := by
  have fields := split_tag (tag := 3) (by decide) a b
  have positive : equal a b ≠ 0 := by unfold equal tagged; omega
  unfold Eval
  rw [decode, dite_eq_right positive]
  simp only [equal, fields.1, fields.2, Named.eval]

theorem eval_code {V : Type} (E : V → V → Prop) (values : Nat → V) (f : Formula) :
    Eval E values (code f) ↔ f.eval E values := by
  induction f generalizing values with
  | truth => exact ⟨fun _ => trivial, fun _ => eval_zero E values⟩
  | imp a b left right => simp only [code, Named.eval, eval_imp, left, right]
  | mem a b => exact eval_mem E values a b
  | all a b ih => simp only [code, Named.eval, eval_all, ih]
  | eq a b => exact eval_equal E values a b

theorem refutation_false {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (values : Nat → V) : ¬Eval E values 1 := by
  rw [show (1 : Nat) = mem 0 0 by decide, eval_mem]
  exact irrefl _

theorem eval_negation {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (values : Nat → V) (f : Nat) : Eval E values (negation f) ↔ ¬ Eval E values f := by
  rw [negation, eval_imp]
  exact ⟨fun h hf => refutation_false irrefl values (h hf), fun h hf => (h hf).elim⟩

theorem eval_conjunction {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (values : Nat → V) (a b : Nat) : Eval E values (conjunction a b) ↔ Eval E values a ∧ Eval E values b := by
  classical
  simp [conjunction, eval_negation irrefl, eval_imp, Classical.not_imp]

theorem eval_existential {V : Type} {E : V → V → Prop} (irrefl : ∀ x, ¬E x x)
    (values : Nat → V) (label f : Nat) : Eval E values (existential label f) ↔
      ∃ v, Eval E (put values label v) f := by
  classical
  simp [existential, eval_negation irrefl, eval_all, Classical.not_forall]

theorem code_decode (n : Nat) : code (decode n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases empty : n = 0
    · subst n
      rw [decode, dif_pos rfl] <;> rfl
    have left := unpair_left_le (n / 4)
    have right := unpair_right_le (n / 4)
    have aBelow : (unpair (n / 4)).1 < n := by omega
    have bBelow : (unpair (n / 4)).2 < n := by omega
    have remainder : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rw [decode, dif_neg empty]
    rcases remainder with zero | one | two | three
    · simp only [zero, code, imp, tagged, ih _ aBelow, ih _ bBelow, pair_unpair]
      omega
    · simp only [one, code, mem, tagged, pair_unpair]
      omega
    · simp only [two, code, all, tagged, ih _ aBelow, pair_unpair]
      omega
    · simp only [three, code, equal, tagged, pair_unpair]
      omega

end I0_387.Source.NativeSemantics

namespace I0_387.Source

def Named.LabelsBelow (bound : Nat) : Named → Prop
  | .truth => True
  | .imp a b => a.LabelsBelow bound ∧ b.LabelsBelow bound
  | .mem a b | .eq a b => a < bound ∧ b < bound
  | .all a b => a < bound ∧ b.LabelsBelow bound

theorem Named.LabelsBelow.mono {a b : Nat} {p : Named}
    (h : p.LabelsBelow a) (bound : a ≤ b) : p.LabelsBelow b := by
  induction p with
  | truth => trivial
  | imp p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | all x p ih => exact ⟨h.1.trans_le bound, ih h.2⟩
  | mem x y | eq x y => exact ⟨h.1.trans_le bound, h.2.trans_le bound⟩

theorem put_same {U : Type} (s : Nat → U) (x : Nat) (a b : U) :
    put (put s x a) x b = put s x b := by
  funext i
  by_cases h : i = x <;> simp [put, h]

theorem put_current {U : Type} (s : Nat → U) (x : Nat) :
    put s x (s x) = s := by
  funext i
  by_cases h : i = x <;> simp [put, h]

theorem put_distinct {U : Type} (s : Nat → U) (x y : Nat) (h : x ≠ y) (a b : U) :
    put (put s x a) y b = put (put s y b) x a := by
  funext i
  by_cases hy : i = y <;> by_cases hx : i = x <;> simp_all [put]

theorem Named.eval_fresh {V : Type} (E : V → V → Prop) {p : Named} {label : Nat}
    (bound : p.LabelsBelow label) (s : Nat → V) (v : V) :
    p.eval E (put s label v) ↔ p.eval E s := by
  induction p generalizing s with
  | truth => rfl
  | imp a b ia ib => exact imp_congr (ia bound.1 s) (ib bound.2 s)
  | mem a b => simp only [Named.eval, put, ite_eq_right bound.1.ne, ite_eq_right bound.2.ne]
  | eq a b => simp only [Named.eval, put, ite_eq_right bound.1.ne, ite_eq_right bound.2.ne]
  | all a b ih =>
    simp only [Named.eval]
    exact forall_congr' fun x => by
      rw [put_distinct s label a (Ne.symm bound.1.ne)]
      exact ih bound.2 (put s a x)

end I0_387.Source

namespace I0_387.Source.NativeSemantics

open OpenTuring.Encoding.Pairing.Cantor

theorem decoded_labels (code : Nat) : (decode code).LabelsBelow code := by
  induction code using Nat.strongRecOn with
  | ind code ih =>
    rw [decode]
    split
    · trivial
    · have left := unpair_left_le (code / 4)
      have right := unpair_right_le (code / 4)
      have l : (unpair (code / 4)).1 < code := by omega
      have r : (unpair (code / 4)).2 < code := by omega
      split
      · exact ⟨(ih _ r).mono (Nat.le_of_lt r), (ih _ l).mono (Nat.le_of_lt l)⟩
      · exact ⟨r, l⟩
      · exact ⟨r, (ih _ l).mono (Nat.le_of_lt l)⟩
      · exact ⟨r, l⟩

theorem eval_fresh {V : Type} (E : V → V → Prop) (code label : Nat) (enough : code ≤ label)
    (s : Nat → V) (v : V) : Eval E (put s label v) code ↔ Eval E s code :=
  (decode code).eval_fresh E ((decoded_labels code).mono enough) s v

end I0_387.Source.NativeSemantics
