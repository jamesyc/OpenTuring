module
public import OpenTuring.Logic.Membership.Renaming

/-! Stratification of the existing de Bruijn membership language. A type is
an integer label, not a restriction on the domain of quantification. Different
binders have independent labels; occurrences of a free variable share a label.
No set-existence or model-existence assumption enters this syntax layer. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

/-- A stratification with the displayed labels for the free variables. -/
def StratifiedAt (types : Nat → Int) : Formula → Prop
  | .bot => True
  | .mem i j => types i + 1 = types j
  | .eq i j => types i = types j
  | .and p q | .or p q | .imp p q => StratifiedAt types p ∧ StratifiedAt types q
  | .all p | .ex p => ∃ t : Int, StratifiedAt (pushValue types t) p

/-- Existence of a consistent assignment of relative types to the formula. -/
def Stratified (p : Formula) : Prop := ∃ types, StratifiedAt types p

private theorem push_comp_lift (types : Nat → Int) (σ : Nat → Nat) (t : Int) :
    pushValue types t ∘ lift σ = pushValue (types ∘ σ) t := by
  funext i
  cases i <;> rfl

/-- Pulling back a type assignment is valid even for a noninjective renaming.
Thus identifying two variables is allowed precisely when their labels agree. -/
theorem stratifiedAt_rename (p : Formula) (σ : Nat → Nat) (types : Nat → Int) :
    StratifiedAt types (rename σ p) ↔ StratifiedAt (types ∘ σ) p := by
  induction p generalizing σ types with
  | bot | mem i j | eq i j => rfl
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    exact and_congr (hp σ types) (hq σ types)
  | all p ih | ex p ih =>
    exact exists_congr fun t => by
      simpa only [push_comp_lift] using ih (lift σ) (pushValue types t)

/-- Rename free variables with a compatible target type assignment. -/
theorem StratifiedAt.rename {p : Formula} {types target : Nat → Int}
    (h : StratifiedAt types p) (σ : Nat → Nat)
    (compatible : ∀ i, target (σ i) = types i) :
    StratifiedAt target (OpenTuring.Logic.Membership.rename σ p) := by
  apply (stratifiedAt_rename p σ target).mpr
  have same : target ∘ σ = types := funext compatible
  simpa only [same] using h

/-- Renaming distinct free variables to distinct names preserves stratification. -/
theorem Stratified.rename {p : Formula} (h : Stratified p) (σ : Nat → Nat)
    (injective : ∀ {i j}, σ i = σ j → i = j) : Stratified (OpenTuring.Logic.Membership.rename σ p) := by
  classical
  obtain ⟨types, typed⟩ := h
  let target : Nat → Int := fun j =>
    if found : ∃ i, σ i = j then types (Classical.choose found) else 0
  refine ⟨target, typed.rename σ ?_⟩
  intro i
  have found : ∃ j, σ j = σ i := ⟨i, rfl⟩
  simp only [target, dite_eq_left found]
  exact congrArg types (injective (Classical.choose_spec found))

/-- A new variable can be assigned any type when the old formula is shifted. -/
theorem StratifiedAt.shift {p : Formula} {types : Nat → Int}
    (h : StratifiedAt types p) (t : Int) :
    StratifiedAt (pushValue types t) (OpenTuring.Logic.Membership.shift p) :=
  h.rename Nat.succ (fun _ => rfl)

theorem Stratified.shift {p : Formula} (h : Stratified p) : Stratified (OpenTuring.Logic.Membership.shift p) := by
  obtain ⟨types, typed⟩ := h
  exact ⟨pushValue types 0, typed.shift 0⟩

/-- Substitution preserves a typing when the instantiating variable has the
type selected for the removed binder. Arbitrary substitution need not do so. -/
theorem StratifiedAt.subst {p : Formula} {types : Nat → Int} (t : Nat)
    (h : StratifiedAt (pushValue types (types t)) p) :
    StratifiedAt types (OpenTuring.Logic.Membership.subst t p) := by
  apply h.rename (substMap t)
  intro i
  cases i <;> rfl

/-- The labels of variables outside the scope do not affect stratification. -/
theorem stratifiedAt_agree {p : Formula} {n : Nat} (bound : Bound p n)
    (types target : Nat → Int) (agree : ∀ i, i < n → types i = target i) :
    StratifiedAt types p ↔ StratifiedAt target p := by
  induction p generalizing n types target with
  | bot => rfl
  | mem i j | eq i j => simp only [StratifiedAt, agree i bound.1, agree j bound.2]
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    exact and_congr (hp bound.1 types target agree) (hq bound.2 types target agree)
  | all p ih | ex p ih =>
    apply exists_congr
    intro t
    apply ih bound (pushValue types t) (pushValue target t)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact agree i (by omega)

/-- A common translation of every type label preserves stratification. -/
theorem StratifiedAt.translate {p : Formula} {types : Nat → Int}
    (h : StratifiedAt types p) (k : Int) :
    StratifiedAt (fun i => types i + k) p := by
  induction p generalizing types with
  | bot => trivial
  | mem i j => dsimp [StratifiedAt] at h ⊢; omega
  | eq i j => exact congrArg (fun t => t + k) h
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    exact ⟨hp h.1, hq h.2⟩
  | all p ih | ex p ih =>
    obtain ⟨t, typed⟩ := h
    refine ⟨t + k, ?_⟩
    have same : (fun i => pushValue types t i + k) =
        pushValue (fun i => types i + k) (t + k) := by
      funext i
      cases i <;> rfl
    simpa only [same] using ih typed

theorem StratifiedAt.sourceIff {p q : Formula} {types : Nat → Int}
    (hp : StratifiedAt types p) (hq : StratifiedAt types q) :
    StratifiedAt types (OpenTuring.Logic.Membership.sourceIff p q) := ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩

/-- Binding a free variable does not destroy an existing stratification. -/
theorem Stratified.all {p : Formula} (h : Stratified p) : Stratified (.all p) := by
  obtain ⟨types, typed⟩ := h
  refine ⟨fun i => types (i + 1), types 0, ?_⟩
  have same : pushValue (fun i => types (i + 1)) (types 0) = types := by
    funext i
    cases i <;> rfl
  simpa only [same] using typed

theorem Stratified.ex {p : Formula} (h : Stratified p) : Stratified (.ex p) :=
  h.all

theorem Stratified.allPrefix {p : Formula} (h : Stratified p) (n : Nat) :
    Stratified (OpenTuring.Logic.Membership.allPrefix n p) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.all

/-- The Russell membership test cannot occur as a stratified comprehension body. -/
theorem not_stratified_self_mem (i : Nat) : ¬ Stratified (.mem i i) := by
  rintro ⟨types, typed⟩
  have : types i + 1 = types i := typed
  omega

theorem not_stratified_russell (i : Nat) : ¬ Stratified (Neg (.mem i i)) := by
  rintro ⟨types, typed, _⟩
  exact not_stratified_self_mem i ⟨types, typed⟩

end OpenTuring.Theory.NF
