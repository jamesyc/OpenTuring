module
public import I0_387.Compatibility.StatementSyntax
public import OpenTuring.Theory.I0.Axiom

/-! The Foundation I₀ sentence in the published named-formula syntax. -/
@[expose] public section

namespace I0_387.Standalone

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic (NamedFormula)
open I0451.Standalone (assign eval)

def binderLabel (depth : Nat) : Nat := 2 * depth + 4

def termLabel {n : Nat} (bound : Fin n → Nat) : SetTheorySemiterm Empty n → Nat
  | .bvar i => bound i
  | .fvar i => nomatch i
  | .func f _ => nomatch f

def neg (p : NamedFormula) : NamedFormula := .imp p .falsity

def fromSet : {n : Nat} → SetTheorySemisentence n → (Fin n → Nat) → Nat → NamedFormula
  | _, .verum, _, _ => .truth
  | _, .falsum, _, _ => .falsity
  | _, .rel .eq t, b, _ => .equal (termLabel b (t 0)) (termLabel b (t 1))
  | _, .rel .mem t, b, _ => .mem (termLabel b (t 0)) (termLabel b (t 1))
  | _, .nrel .eq t, b, _ => neg (.equal (termLabel b (t 0)) (termLabel b (t 1)))
  | _, .nrel .mem t, b, _ => neg (.mem (termLabel b (t 0)) (termLabel b (t 1)))
  | _, .and p q, b, d => neg (.imp (fromSet p b d) (neg (fromSet q b d)))
  | _, .or p q, b, d => .imp (neg (fromSet p b d)) (fromSet q b d)
  | _, .all p, b, d => .all (binderLabel d) (fromSet p (binderLabel d :> b) (d + 1))
  | _, .exs p, b, d => neg (.all (binderLabel d) (neg (fromSet p (binderLabel d :> b) (d + 1))))

def labels : NamedFormula → List Nat
  | .truth | .falsity => []
  | .mem x y | .equal x y => [x, y]
  | .imp p q => labels p ++ labels q
  | .all x p => x :: labels p

/-- Use the published prefix of universal binders, in label traversal order. -/
def ofFoundationSentence (p : SetTheorySentence) : NamedFormula :=
  let body := fromSet p Fin.elim0 0
  (labels body).foldr .all body

/-- The proper ultrapower sentence of I₀ in the published membership language. -/
def i0Axiom : NamedFormula := ofFoundationSentence OpenTuring.Theory.I0.properUltrapowerSentence

private theorem free_mem_labels {label : Nat} {p : NamedFormula} (h : label ∈ p.freeLabels) :
    label ∈ labels p := by
  induction p with
  | truth | falsity | mem | equal => exact h
  | imp p q hp hq =>
    simp only [NamedFormula.freeLabels, List.mem_append] at h
    exact List.mem_append.mpr (h.imp hp hq)
  | all x p ih =>
    apply List.mem_cons_of_mem
    apply ih
    exact (List.mem_filter.mp h).1

private theorem not_free_of_mem_prefix (p : NamedFormula) {label : Nat} (names : List Nat)
    (h : label ∈ names) : label ∉ (names.foldr .all p).freeLabels := by
  induction names with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x rest ih =>
    rw [List.foldr_cons]
    intro free
    obtain ⟨free, different⟩ := List.mem_filter.mp free
    rcases List.mem_cons.mp h with eq | earlier
    · simp [eq] at different
    · exact ih earlier free

theorem ofFoundationSentence_closed (p : SetTheorySentence) :
    (ofFoundationSentence p).freeLabels = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun label h => ?_
  unfold ofFoundationSentence at h
  let body := fromSet p Fin.elim0 0
  have original {names : List Nat} {p : NamedFormula}
      (h : label ∈ (names.foldr .all p).freeLabels) : label ∈ p.freeLabels := by
    induction names with
    | nil => exact h
    | cons x xs ih => exact ih (List.mem_filter.mp h).1
  exact not_free_of_mem_prefix body (labels body) (free_mem_labels (original h)) h

theorem i0Axiom_closed : i0Axiom.freeLabels = [] := ofFoundationSentence_closed _

section

variable {V : Type} [SetStructure V]

local notation "E" => (fun x y : V => x ∈ y)

private theorem termLabel_eval {n : Nat} (b : Fin n → Nat) (s : Nat → V)
    (t : SetTheorySemiterm Empty n) : s (termLabel b t) = t.val (s ∘ b) Empty.elim := by
  cases t with
  | bvar i => rfl
  | fvar i => exact nomatch i
  | func f _ => exact nomatch f

omit [SetStructure V] in
private theorem bound_assign {n : Nat} (b : Fin n → Nat) (s : Nat → V) {d : Nat}
    (earlier : ∀ i, b i < binderLabel d) (v : V) :
    assign s (binderLabel d) v ∘ (binderLabel d :> b) = v :> (s ∘ b) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [assign]
  | succ i => simp [assign, Function.comp_def, (earlier i).ne]

private theorem bound_next {n : Nat} (b : Fin n → Nat) (d : Nat)
    (earlier : ∀ i, b i < binderLabel d) (i : Fin (n + 1)) :
    (binderLabel d :> b) i < binderLabel (d + 1) := by
  cases i using Fin.cases with
  | zero => simp [binderLabel]
  | succ i =>
    have hi := earlier i
    simp [binderLabel] at hi ⊢
    omega

private theorem termLabels_eval {n : Nat} (b : Fin n → Nat) (s : Nat → V)
    (t : Fin 2 → SetTheorySemiterm Empty n) :
    Semiterm.val (s ∘ b) Empty.elim ∘ t = ![s (termLabel b (t 0)), s (termLabel b (t 1))] := by
  rw [Matrix.fun_eq_vec_two (Semiterm.val (s ∘ b) Empty.elim ∘ t)]
  simp only [Function.comp_apply, termLabel_eval]

theorem fromSet_eval {n : Nat} (p : SetTheorySemisentence n)
    (b : Fin n → Nat) (d : Nat) (earlier : ∀ i, b i < binderLabel d) (s : Nat → V) :
    eval E s (fromSet p b d) ↔ p.Eval (s ∘ b) Empty.elim := by
  classical
  induction p using Semiformula.rec' generalizing d s with
  | hverum => rfl
  | hfalsum => rfl
  | hrel r t => cases r <;> simp [fromSet, eval, Semiformula.eval_rel, termLabels_eval] <;> rfl
  | hnrel r t => cases r <;> simp [fromSet, neg, eval, Semiformula.eval_nrel, termLabels_eval] <;> rfl
  | hand p q hp hq =>
    simpa [fromSet, neg, eval] using (hp b d earlier s).and (hq b d earlier s)
  | hor p q hp hq =>
    change (¬eval E s (fromSet p b d) → eval E s (fromSet q b d)) ↔
      p.Eval (s ∘ b) Empty.elim ∨ q.Eval (s ∘ b) Empty.elim
    rw [hp b d earlier s, hq b d earlier s]
    tauto
  | hall p ih =>
    change (∀ v : V, eval E (assign s (binderLabel d) v) (fromSet p (binderLabel d :> b) (d + 1))) ↔ _
    simp only [Semiformula.eval_all]
    refine forall_congr' fun v => ?_
    rw [ih _ _ (bound_next b d earlier), bound_assign b s earlier v]
  | hexs p ih =>
    change (¬∀ v : V, ¬eval E (assign s (binderLabel d) v) (fromSet p (binderLabel d :> b) (d + 1))) ↔ _
    simp only [Classical.not_forall, not_not, Semiformula.eval_ex]
    refine exists_congr fun v => ?_
    rw [ih _ _ (bound_next b d earlier), bound_assign b s earlier v]

theorem ofFoundationSentence_eval [Nonempty V] (p : SetTheorySentence) (s : Nat → V) :
    eval E s (ofFoundationSentence p) ↔ V↓[ℒₛₑₜ] ⊧ p := by
  let body := fromSet p Fin.elim0 0
  have body_eval (env : Nat → V) : eval E env body ↔ V↓[ℒₛₑₜ] ⊧ p := by
    simpa [body, models_iff, Semiformula.Realize, Matrix.empty_eq] using
      fromSet_eval p Fin.elim0 0 (fun i => i.elim0) env
  suffices ∀ (names : List Nat) (env : Nat → V),
      eval E env (names.foldr .all body) ↔ V↓[ℒₛₑₜ] ⊧ p by
    exact this (labels body) s
  intro names
  induction names with
  | nil => exact body_eval
  | cons x xs ih =>
    intro env
    change (∀ v : V, eval E (assign env x v) (xs.foldr .all body)) ↔ _
    simp only [ih, forall_const]

theorem i0Axiom_eval [Nonempty V] (s : Nat → V) :
    eval E s i0Axiom ↔ V↓[ℒₛₑₜ] ⊧ OpenTuring.Theory.I0.properUltrapowerSentence :=
  ofFoundationSentence_eval _ _

end

end I0_387.Standalone
