module
public import I0_387.Source.NamedLogic
public import I0_387.Source.NamedSyntax

@[expose] public section

namespace I0_387Native.NamedTransport

open OpenTuring.Calculus.SevenHead.Generic
open NamedFormula (labels binders changeFree standardize standardized_binders standardized_labels changeFree_removes)

variable {C : CalculusConfig}

local notation "N" => namedLogic C
local notation "K" => OpenTuring.Calculus.SevenHead.Generic.EqLogic.toLogic (namedLogic C)

theorem vacuous (p : NamedFormula) {x : Nat} (absent : x ∉ p.labels) :
    (K).Prov ((K).imp p.code ((K).all x p.code)) := by
  induction p with
  | truth => exact (K).mp ((K).gen x (namedLogic_truth C)) ((K).k _ _)
  | falsity => exact (K).botVacuity x
  | mem a b =>
    simp only [labels, List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
    exact (N).memVac a b x absent.1 absent.2
  | equal a b =>
    simp only [labels, List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
    exact (N).eVac a b x absent.1 absent.2 trivial trivial trivial
  | imp a b ha hb =>
    simp only [labels, List.mem_append, not_or] at absent
    exact (K).implicationVacuity x _ _ (ha absent.1) (hb absent.2)
  | all a b hb =>
    exact (K).universalVacuity x a _ (hb fun h => absent (List.mem_cons_of_mem _ h))

private theorem atomIff (atom : Nat → Nat) (step : ∀ a b : Nat,
    (K).Prov ((K).imp ((N).E a b) ((K).imp (atom a) (atom b)))) (a b : Nat) :
    (K).Prov ((K).imp ((N).E a b) ((K).iff (atom a) (atom b))) := by
  have same : (K).Ctx [(N).E a b] ((N).E a b) := .head
  have swap : (K).Ctx [(N).E a b] ((N).E b a) := .mp same (.thm ((N).eSymm a b trivial trivial))
  exact (Logic.Ctx.iffIntro
    (.mp .head (.mp (same.up _) (.thm (step a b))))
    (.mp .head (.mp (swap.up _) (.thm (step b a))))).deduction.empty

private theorem atomChange (atom : Nat → Nat) (law : ∀ a b : Nat,
    (K).Prov ((K).imp ((N).E a b) ((K).iff (atom a) (atom b)))) (x y a : Nat) :
    (K).Ctx [(N).E x y] ((K).iff (atom a) (atom (if a = x then y else a))) := by
  by_cases eq : a = x
  · subst a
    rw [if_pos rfl]
    exact .mp .head (.thm (law x y))
  · rw [if_neg eq]
    exact .iffRefl _

/-- Substitute a fresh free name under a single equality hypothesis. -/
private theorem changeFree_under_eq (p : NamedFormula) {x y : Nat} (fresh : y ∉ p.labels) :
    (K).Ctx [(N).E x y] ((K).iff p.code (p.changeFree x y).code) := by
  induction p with
  | truth => exact .iffRefl _
  | falsity => exact .iffRefl _
  | mem a b =>
    rw [changeFree]
    exact
      (atomChange (fun u => (K).mem u b) (fun u v => atomIff _ (fun s t => namedLogic_mem_left C s t b) u v)
        x y a).iffTrans
      (atomChange ((K).mem (if a = x then y else a))
        (fun u v => atomIff _ (fun s t => namedLogic_mem_right C s t (if a = x then y else a)) u v) x y b)
  | equal a b =>
    rw [changeFree]
    exact
      (atomChange (fun u => (N).E u b) (fun _ _ => (N).eLeftIff trivial trivial trivial) x y a).iffTrans
      (atomChange ((N).E (if a = x then y else a)) (fun _ _ => (N).eRightIff trivial trivial trivial) x y b)
  | imp a b ha hb =>
    simp only [labels, List.mem_append, not_or] at fresh
    exact (ha fresh.1).impCongr (hb fresh.2)
  | all a b hb =>
    simp only [labels, List.mem_cons, not_or] at fresh
    by_cases bound : a = x
    · rw [changeFree, if_pos bound]
      exact .iffRefl _
    · simp only [changeFree, if_neg bound, NamedFormula.code]
      exact Logic.Ctx.allCongr a (fun e hit => by
        rw [List.mem_singleton.mp hit]
        exact (N).eVac x y a bound (Ne.symm fresh.1) trivial trivial trivial) (hb fresh.2)

private theorem renameBinder (p : NamedFormula) {x y : Nat} (distinct : x ≠ y)
    (fresh : y ∉ p.labels) (free : x ∉ p.binders) :
    (K).Prov ((K).iff (NamedFormula.all x p).code (NamedFormula.all y (p.changeFree x y)).code) := by
  let next := p.changeFree x y
  have absent : x ∉ next.labels := p.changeFree_removes distinct free
  have forward : (K).Ctx [(N).E y x] ((K).iff p.code next.code) := by
    apply (changeFree_under_eq p fresh).cut
    intro a hit
    rw [List.mem_singleton.mp hit]
    exact .mp .head (.thm ((N).eSymm y x trivial trivial))
  have openBefore := (N).specialize distinct trivial trivial forward.andLeft.deduction.empty (vacuous next absent)
  have openAfter := (N).specialize distinct.symm trivial trivial
    (changeFree_under_eq p fresh).andRight.deduction.empty (vacuous p fresh)
  have left : (K).Ctx [(NamedFormula.all x p).code] next.code := .mp .head (.thm openBefore)
  have right : (K).Ctx [(NamedFormula.all y next).code] p.code := .mp .head (.thm openAfter)
  exact (Logic.Ctx.iffIntro
    (left.generalize y (fun _ hit => List.mem_singleton.mp hit ▸
      vacuous (.all x p) (by simp [labels, fresh, distinct.symm])))
    (right.generalize x (fun _ hit => List.mem_singleton.mp hit ▸
      vacuous (.all y next) (by simp [labels, absent, distinct])))).empty

/-- Reuse the reference's binder standardization in the parameterized recoded
calculus, with no restrictions on the original source labels. -/
theorem standardize_provable (p : NamedFormula) (names : Nat → Nat) (depth : Nat)
    (injective : Function.Injective names) (fresh : ∀ i, names i ∉ p.labels) :
    (K).Prov ((K).iff p.code (p.standardize names depth).code) := by
  induction p generalizing depth with
  | imp a b ha hb =>
    exact (Logic.Ctx.impCongr (.thm (ha depth fun i h => fresh i (List.mem_append_left _ h)))
      (.thm (hb depth fun i h => fresh i (List.mem_append_right _ h)))).empty
  | all x p ih =>
    let inner := p.standardize names (depth + 1)
    have compiled := ih (depth + 1) fun i h => fresh i (List.mem_cons_of_mem _ h)
    have oldFree : x ∉ inner.binders := by
      intro hit
      obtain ⟨i, _, eq⟩ := standardized_binders hit
      exact fresh i (eq ▸ List.mem_cons_self)
    have newFresh : names depth ∉ inner.labels := by
      intro hit
      rcases standardized_labels hit with old | ⟨i, larger, eq⟩
      · exact fresh depth (List.mem_cons_of_mem _ old)
      · have same := injective eq
        omega
    have distinct : x ≠ names depth := fun eq => fresh depth (eq ▸ List.mem_cons_self)
    have lift := Logic.Ctx.allCongr x (Γ := []) (fun _ h => (List.not_mem_nil h).elim) (.thm compiled)
    exact (lift.iffTrans (.thm (renameBinder inner distinct newFresh oldFree))).empty
  | _ => exact (Logic.Ctx.iffRefl _).empty

end I0_387Native.NamedTransport
