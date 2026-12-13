module
public import OpenTuring.SetTheory.Forcing.Language

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory.Forcing

open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.FirstOrder.Expanded (Argument Fragment)
variable {V : Type v} {S : Semantics V}

namespace Language

variable (L : Language S)

def edgeArgs (p x y : Argument V) : Nat → Argument V
  | 0 => p
  | 1 => x
  | _ + 2 => y

def strengthen (q p : Argument V) : Expanded.Formula V :=
  L.refines.substitute (Expanded.binaryArguments q p)

def orderTest (p x y : Argument V) : Expanded.Formula V :=
  L.edge.substitute (edgeArgs p x y)

theorem strengthen_scope {d : Nat} {q p : Argument V} (hq : q.bound d) (hp : p.bound d) :
    Expanded.Bound (L.strengthen q p) d :=
  Expanded.substitute_bound _ L.refines_scope fun i _ => by
    simp only [Expanded.binaryArguments]
    split <;> assumption

theorem orderTest_scope {d : Nat} {p x y : Argument V} (hp : p.bound d) (hx : x.bound d) (hy : y.bound d) :
    Expanded.Bound (L.orderTest p x y) d :=
  Expanded.substitute_bound _ L.edge_scope fun i _ => by
    cases i with
    | zero => exact hp
    | succ i =>
      cases i with
      | zero => exact hx
      | succ i => exact hy

abbrev ground : Expanded.Formula V → (Nat → V) → Prop :=
  Expanded.eval S.mem (fun _ _ => False) id

theorem strengthen_eval (q p : Argument V) (s : Nat → V) :
    ground (S := S) (L.strengthen q p) s ↔ S.refines (q.value id s) (p.value id s) :=
  (Expanded.eval_substitute _ _ id _ _ _).trans (L.refines_eval _)

theorem orderTest_eval (p x y : Argument V) (s : Nat → V) :
    ground (S := S) (L.orderTest p x y) s ↔ S.edge (p.value id s) (x.value id s) (y.value id s) :=
  (Expanded.eval_substitute _ _ id _ _ _).trans (L.edge_eval _)

def negSlots : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

def exSlots : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 4

/-- The leading free variable names the condition. Negation and the
existential clause quantify over stronger conditions in the base model. -/
def translation : Fragment V → Expanded.Formula V
  | .bot => .bot
  | .eq a b => .eq (a.rename Nat.succ) (b.rename Nat.succ)
  | .mem a b => .mem (a.rename Nat.succ) (b.rename Nat.succ)
  | .order a b => L.orderTest (.variable 0) (a.rename Nat.succ) (b.rename Nat.succ)
  | .and a b => .and (translation a) (translation b)
  | .neg a => .all (.imp (L.strengthen (.variable 0) (.variable 1))
      (Expanded.neg (Expanded.rename negSlots (translation a))))
  | .ex a => .all (.imp (L.strengthen (.variable 0) (.variable 1))
      (.ex (.and (L.strengthen (.variable 0) (.variable 1)) (.ex (Expanded.rename exSlots (translation a))))))

private theorem negSlots_bound {i n : Nat} (h : i < n + 1) : negSlots i < n + 2 := by
  cases i with
  | zero => simp [negSlots]
  | succ k => change k + 2 < n + 2; omega

private theorem exSlots_bound {i n : Nat} (h : i < n + 2) : exSlots i < n + 4 := by
  cases i with
  | zero => simp [exSlots]
  | succ k =>
    cases k with
    | zero => simp [exSlots]
    | succ k => change k + 4 < n + 4; omega

theorem translation_scope (p : Fragment V) {n : Nat} (h : p.bound n) :
    Expanded.Bound (L.translation p) (n + 1) := by
  induction p generalizing n with
  | bot => trivial
  | eq a b | mem a b =>
    exact ⟨Expanded.arg_rename_bound h.1 (fun _ => Nat.succ_lt_succ),
      Expanded.arg_rename_bound h.2 (fun _ => Nat.succ_lt_succ)⟩
  | order a b =>
    exact L.orderTest_scope (Nat.zero_lt_succ _)
      (Expanded.arg_rename_bound h.1 (fun _ => Nat.succ_lt_succ))
      (Expanded.arg_rename_bound h.2 (fun _ => Nat.succ_lt_succ))
  | and a b ia ib => exact ⟨ia h.1, ib h.2⟩
  | neg a ih =>
    exact ⟨L.strengthen_scope (q := .variable 0) (p := .variable 1) (Nat.zero_lt_succ _) (by change 1 < _; omega), ⟨Expanded.rename_bound _ (ih h)
      (fun _ => negSlots_bound), trivial⟩⟩
  | ex a ih =>
    exact ⟨L.strengthen_scope (q := .variable 0) (p := .variable 1) (Nat.zero_lt_succ _) (by change 1 < _; omega),
      ⟨L.strengthen_scope (q := .variable 0) (p := .variable 1) (Nat.zero_lt_succ _) (by change 1 < _; omega),
        Expanded.rename_bound _ (ih h) (fun _ => exSlots_bound)⟩⟩

private theorem negEnv (s : Nat → V) (p q : V) :
    pushValue (pushValue s p) q ∘ negSlots = pushValue s q := by
  funext i
  cases i <;> rfl

private theorem exEnv (s : Nat → V) (p q r x : V) :
    pushValue (pushValue (pushValue (pushValue s p) q) r) x ∘ exSlots = pushValue (pushValue s x) r := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem translation_eval (formula : Fragment V) (p : V) (env : Nat → V) :
    ground (S := S) (L.translation formula) (pushValue env p) ↔ S.Forces formula p env := by
  induction formula generalizing p env with
  | bot => rfl
  | eq a b | mem a b =>
    simp only [translation, ground, Expanded.eval, Expanded.eval_argument_rename, Semantics.Forces]
    rfl
  | order a b =>
    rw [translation, L.orderTest_eval]
    simp only [Expanded.eval_argument_rename]
    rfl
  | and a b ia ib => exact and_congr (ia p env) (ib p env)
  | neg a ih =>
    change (∀ q, ground (S := S) (L.strengthen (.variable 0) (.variable 1)) (pushValue (pushValue env p) q) →
      ¬ground (S := S) (Expanded.rename negSlots (L.translation a)) (pushValue (pushValue env p) q)) ↔ _
    apply forall_congr'
    intro q
    refine imp_congr (L.strengthen_eval _ _ _) (not_congr ?_)
    exact (Expanded.eval_rename _ _ id _ _ _).trans (by rw [negEnv]; exact ih q env)
  | ex a ih =>
    change (∀ q, ground (S := S) (L.strengthen (.variable 0) (.variable 1)) (pushValue (pushValue env p) q) →
      ∃ r, ground (S := S) (L.strengthen (.variable 0) (.variable 1)) (pushValue (pushValue (pushValue env p) q) r) ∧
      ∃ x, ground (S := S) (Expanded.rename exSlots (L.translation a))
        (pushValue (pushValue (pushValue (pushValue env p) q) r) x)) ↔ _
    apply forall_congr'
    intro q
    refine imp_congr (L.strengthen_eval _ _ _) ?_
    apply exists_congr
    intro r
    refine and_congr (L.strengthen_eval _ _ _) ?_
    apply exists_congr
    intro x
    exact (Expanded.eval_rename _ _ id _ _ _).trans (by rw [exEnv]; exact ih r (pushValue env x))

end Language

end OpenTuring.SetTheory.Forcing
