module
public import OpenTuring.Logic.Stratification

/-! Finite-arity predicates defined by stratified membership formulas with
parameters. Parameters may occupy independent slots even when their semantic
values agree. This layer composes formulas only. The NF and NFU model
adapters impose their own comprehension and sethood requirements.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

/-- Input variables precede a separate sequence of parameter slots. Every
formula uses only finitely many slots, though the assignment is total. -/
def withParameters {X : Type u} {n : Nat} (args : Fin n → X) (parameters : Nat → X) : Nat → X :=
  fun i => if h : i < n then args ⟨i, h⟩ else parameters (i - n)

@[simp] theorem withParameters_input {X : Type u} {n : Nat}
    (args : Fin n → X) (parameters : Nat → X) (i : Fin n) :
    withParameters args parameters i = args i := by
  simp [withParameters, i.isLt]

@[simp] theorem withParameters_parameter {X : Type u} {n : Nat}
    (args : Fin n → X) (parameters : Nat → X) (i : Nat) :
    withParameters args parameters (n + i) = parameters i := by
  have big : ¬ n + i < n := by omega
  simp [withParameters, big]

private def alternate {X : Type u} (p q : Nat → X) (i : Nat) : X :=
  if i % 2 = 0 then p (i / 2) else q (i / 2)

private def lane (n side i : Nat) : Nat :=
  if i < n then i else n + 2 * (i - n) + side

private theorem withParameters_left {X : Type u} {n : Nat}
    (args : Fin n → X) (p q : Nat → X) (i : Nat) :
    withParameters args (alternate p q) (lane n 0 i) = withParameters args p i := by
  by_cases h : i < n
  · simp [lane, h, withParameters]
  · have big : ¬ n + 2 * (i - n) < n := by omega
    simp [lane, h, withParameters, big, alternate]

private theorem withParameters_right {X : Type u} {n : Nat}
    (args : Fin n → X) (p q : Nat → X) (i : Nat) :
    withParameters args (alternate p q) (lane n 1 i) = withParameters args q i := by
  by_cases h : i < n
  · simp [lane, h, withParameters]
  · have big : ¬ n + 2 * (i - n) + 1 < n := by omega
    have sub : n + 2 * (i - n) + 1 - n = 2 * (i - n) + 1 := by omega
    have div : (2 * (i - n) + 1) / 2 = i - n := by omega
    simp [lane, h, withParameters, big, sub, alternate, Nat.add_mod, div]

private def remap {n m : Nat} (σ : Fin n → Fin m) (i : Nat) : Nat :=
  if h : i < n then σ ⟨i, h⟩ else m + (i - n)

private theorem withParameters_remap {X : Type u} {n m : Nat}
    (args : Fin m → X) (parameters : Nat → X) (σ : Fin n → Fin m) (i : Nat) :
    withParameters args parameters (remap σ i) =
      withParameters (args ∘ σ) parameters i := by
  by_cases h : i < n
  · simp [remap, h, withParameters, (σ ⟨i,h⟩).isLt]
  · have big : ¬ m + (i - n) < m := by omega
    simp [remap, h, withParameters, big]

private theorem withParameters_cons {X : Type u} {n : Nat}
    (args : Fin n → X) (parameters : Nat → X) (x : X) :
    withParameters (Fin.cases x args) parameters = pushValue (withParameters args parameters) x := by
  funext i
  cases i with
  | zero => simp [withParameters, pushValue]
  | succ i =>
    by_cases h : i < n
    · have hs : i + 1 < n + 1 := by omega
      simp only [withParameters, pushValue, dite_eq_left h, dite_eq_left hs]
      rfl
    · have hs : ¬i + 1 < n + 1 := by omega
      simp [withParameters, pushValue, h, hs]

/-- The displayed predicate has a stratified formula with these exact relative
input types. Parameter occurrences are named separately from its inputs. -/
def Definable {V : Type u} (E : V → V → Prop) {n : Nat}
    (types : Fin n → Int) (P : (Fin n → V) → Prop) : Prop :=
  ∃ p : Formula, ∃ parameters : Nat → V, ∃ parameterTypes : Nat → Int,
    StratifiedAt (withParameters types parameterTypes) p ∧
    ∀ args, eval E p (withParameters args parameters) ↔ P args

namespace Definable
variable {V : Type u} {E : V → V → Prop} {n m : Nat}
variable {types : Fin n → Int} {P Q : (Fin n → V) → Prop}

theorem congr (h : Definable E types P) (same : ∀ args, P args ↔ Q args) :
    Definable E types Q := by
  obtain ⟨p, parameters, levels, typed, correct⟩ := h
  exact ⟨p, parameters, levels, typed, fun args => (correct args).trans (same args)⟩

/-- Equivalent type vectors describe the same stratification requirement. -/
theorem retype (h : Definable E types P) (target : Fin n → Int)
    (same : ∀ i, types i = target i) : Definable E target P := by
  have equality : types = target := funext same
  exact equality ▸ h

theorem falsity [Nonempty V] : Definable E types (fun _ => False) :=
  ⟨.bot, fun _ => Classical.choice ‹Nonempty V›, fun _ => 0, trivial, fun _ => Iff.rfl⟩

theorem eq [Nonempty V] (i j : Fin n) (same : types i = types j) :
    Definable E types (fun args => args i = args j) := by
  refine ⟨.eq i j, fun _ => Classical.choice ‹Nonempty V›, fun _ => 0, ?_, ?_⟩
  · simpa only [StratifiedAt, withParameters_input] using same
  · intro args
    simp only [eval, withParameters_input]

theorem mem [Nonempty V] (i j : Fin n) (next : types i + 1 = types j) :
    Definable E types (fun args => E (args i) (args j)) := by
  refine ⟨.mem i j, fun _ => Classical.choice ‹Nonempty V›, fun _ => 0, ?_, ?_⟩
  · simpa only [StratifiedAt, withParameters_input] using next
  · intro args
    simp only [eval, withParameters_input]

/-- A parameter can occur at the same type as the chosen input variable. -/
theorem eq_parameter (i : Fin n) (x : V) :
    Definable E types (fun args => args i = x) := by
  refine ⟨.eq i n, fun _ => x, fun _ => types i, ?_, ?_⟩
  · simp [StratifiedAt, withParameters, i.isLt]
  · intro args
    simp [eval, withParameters, i.isLt]

/-- Membership in a fixed parameter set has no restriction on other inputs. -/
theorem mem_parameter (i : Fin n) (x : V) :
    Definable E types (fun args => E (args i) x) := by
  refine ⟨.mem i n, fun _ => x, fun _ => types i + 1, ?_, ?_⟩
  · simp [StratifiedAt, withParameters, i.isLt]
  · intro args
    simp [eval, withParameters, i.isLt]

private theorem combine (hp : Definable E types P) (hq : Definable E types Q)
    (constructor : Formula → Formula → Formula) (op : Prop → Prop → Prop)
    (typed_constructor : ∀ levels p q,
      StratifiedAt levels (constructor p q) ↔ StratifiedAt levels p ∧ StratifiedAt levels q)
    (eval_constructor : ∀ p q args,
      eval E (constructor p q) args ↔ op (eval E p args) (eval E q args))
    (congr_op : ∀ {a b c d : Prop}, (a ↔ c) → (b ↔ d) → (op a b ↔ op c d)) :
    Definable E types (fun args => op (P args) (Q args)) := by
  obtain ⟨p, pp, pt, ptyped, pcorrect⟩ := hp
  obtain ⟨q, qp, qt, qtyped, qcorrect⟩ := hq
  let left := rename (lane n 0) p
  let right := rename (lane n 1) q
  refine ⟨constructor left right, alternate pp qp, alternate pt qt, ?_, ?_⟩
  · apply (typed_constructor _ _ _).mpr
    exact ⟨ptyped.rename _ (withParameters_left types pt qt),
      qtyped.rename _ (withParameters_right types pt qt)⟩
  · intro args
    have left_eval : eval E left (withParameters args (alternate pp qp)) ↔ P args := by
      rw [show left = rename (lane n 0) p from rfl, eval_rename]
      have same : withParameters args (alternate pp qp) ∘ lane n 0 = withParameters args pp :=
        funext (withParameters_left args pp qp)
      rw [same]
      exact pcorrect args
    have right_eval : eval E right (withParameters args (alternate pp qp)) ↔ Q args := by
      rw [show right = rename (lane n 1) q from rfl, eval_rename]
      have same : withParameters args (alternate pp qp) ∘ lane n 1 = withParameters args qp :=
        funext (withParameters_right args pp qp)
      rw [same]
      exact qcorrect args
    exact (eval_constructor _ _ _).trans (congr_op left_eval right_eval)

theorem and (hp : Definable E types P) (hq : Definable E types Q) :
    Definable E types (fun args => P args ∧ Q args) :=
  combine hp hq .and And (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) and_congr

theorem or (hp : Definable E types P) (hq : Definable E types Q) :
    Definable E types (fun args => P args ∨ Q args) :=
  combine hp hq .or Or (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) or_congr

theorem imp (hp : Definable E types P) (hq : Definable E types Q) :
    Definable E types (fun args => P args → Q args) :=
  combine hp hq .imp (fun a b => a → b) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) imp_congr

theorem not (h : Definable E types P) : Definable E types (fun args => ¬P args) := by
  obtain ⟨p, parameters, levels, typed, correct⟩ := h
  exact ⟨.imp p .bot, parameters, levels, ⟨typed, trivial⟩,
    fun args => not_congr (correct args)⟩

theorem iff (hp : Definable E types P) (hq : Definable E types Q) :
    Definable E types (fun args => P args ↔ Q args) :=
  ((hp.imp hq).and (hq.imp hp)).congr (fun _ => ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩)

/-- Renaming can identify input slots only when their specified types agree. -/
theorem rename (h : Definable E types P) (target : Fin m → Int) (σ : Fin n → Fin m)
    (compatible : ∀ i, target (σ i) = types i) :
    Definable E target (fun args => P (args ∘ σ)) := by
  obtain ⟨p, parameters, levels, typed, correct⟩ := h
  refine ⟨OpenTuring.Logic.Membership.rename (remap σ) p, parameters, levels, ?_, ?_⟩
  · apply typed.rename
    intro i
    rw [withParameters_remap]
    have same : target ∘ σ = types := funext compatible
    rw [same]
  · intro args
    rw [eval_rename]
    have same : withParameters args parameters ∘ remap σ = withParameters (args ∘ σ) parameters :=
      funext (withParameters_remap args parameters σ)
    rw [same]
    exact correct _

/-- Shifting every input type by a common integer preserves definability. -/
theorem translate (h : Definable E types P) (offset : Int) :
    Definable E (fun i => types i + offset) P := by
  obtain ⟨p, parameters, levels, typed, correct⟩ := h
  refine ⟨p, parameters, fun i => levels i + offset, ?_, correct⟩
  have same : (fun i => withParameters types levels i + offset) =
      withParameters (fun i => types i + offset) (fun i => levels i + offset) := by
    funext i
    by_cases hi : i < n <;> simp [withParameters, hi]
  simpa only [same] using typed.translate offset

theorem ex (t : Int) {P : (Fin (n+1) → V) → Prop}
    (h : Definable E (Fin.cases t types) P) :
    Definable E types (fun args => ∃ x, P (Fin.cases x args)) := by
  obtain ⟨p, parameters, levels, typed, correct⟩ := h
  refine ⟨.ex p, parameters, levels, ⟨t, ?_⟩, ?_⟩
  · simpa only [withParameters_cons] using typed
  · intro args
    change (∃x, eval E p (pushValue (withParameters args parameters) x)) ↔ _
    apply exists_congr
    intro x
    simpa only [withParameters_cons] using correct (Fin.cases x args)

theorem all (t : Int) {P : (Fin (n+1) → V) → Prop}
    (h : Definable E (Fin.cases t types) P) :
    Definable E types (fun args => ∀ x, P (Fin.cases x args)) := by
  obtain ⟨p, parameters, levels, typed, correct⟩ := h
  refine ⟨.all p, parameters, levels, ⟨t, ?_⟩, ?_⟩
  · simpa only [withParameters_cons] using typed
  · intro args
    change (∀x, eval E p (pushValue (withParameters args parameters) x)) ↔ _
    apply forall_congr'
    intro x
    simpa only [withParameters_cons] using correct (Fin.cases x args)



/-- Bind the first coordinate without requiring the type vector to be written
syntactically as a `Fin.cases` expression. -/
theorem ex_first {types : Fin (n+1) → Int} {P : (Fin (n+1) → V) → Prop}
    (h : Definable E types P) :
    Definable E (fun i => types i.succ) (fun args => ∃ x, P (Fin.cases x args)) := by
  have adjusted := h.retype (Fin.cases (types 0) (fun i => types i.succ)) (by
    intro i
    cases i using Fin.cases <;> rfl)
  exact adjusted.ex (types 0)

theorem all_first {types : Fin (n+1) → Int} {P : (Fin (n+1) → V) → Prop}
    (h : Definable E types P) :
    Definable E (fun i => types i.succ) (fun args => ∀ x, P (Fin.cases x args)) := by
  have adjusted := h.retype (Fin.cases (types 0) (fun i => types i.succ)) (by
    intro i
    cases i using Fin.cases <;> rfl)
  exact adjusted.all (types 0)

/-- Replacing the first input by a parameter retains its assigned type. -/
theorem instantiate (t : Int) {P : (Fin (n+1) → V) → Prop}
    (h : Definable E (Fin.cases t types) P) (value : V) :
    Definable E types (fun args => P (Fin.cases value args)) := by
  have quantified := (h.and (eq_parameter (0 : Fin (n+1)) value)).ex t
  apply quantified.congr
  intro args
  simp only [Fin.cases_zero]
  exact ⟨fun ⟨x, hp, same⟩ => same ▸ hp, fun hp => ⟨value, hp, rfl⟩⟩

end Definable
end OpenTuring.Theory.NF
