module
public import OpenTuring.Logic.Membership.ScopedFormula

/-! A sorted view of the existing membership syntax. Srts label variable
slots and binders; membership is allowed only across the supplied adjacency
relation. The interpretation bounds each quantifier by its actual sort domain.
No set theory or existence of a family of domains is assumed here. -/
@[expose] public section

namespace OpenTuring.Logic.Membership

inductive SortedFormula {Srt : Type u} (Adjacent : Srt → Srt → Prop) :
    {n : Nat} → (Fin n → Srt) → Type u where
  | falsity {n} {types : Fin n → Srt} : SortedFormula Adjacent types
  | equal {n} {types : Fin n → Srt} (i j : Fin n) (same : types i = types j) :
      SortedFormula Adjacent types
  | member {n} {types : Fin n → Srt} (i j : Fin n) (next : Adjacent (types i) (types j)) :
      SortedFormula Adjacent types
  | both {n} {types : Fin n → Srt} (p q : SortedFormula Adjacent types) : SortedFormula Adjacent types
  | either {n} {types : Fin n → Srt} (p q : SortedFormula Adjacent types) : SortedFormula Adjacent types
  | implies {n} {types : Fin n → Srt} (p q : SortedFormula Adjacent types) : SortedFormula Adjacent types
  | all {n} {types : Fin n → Srt} (sort : Srt)
      (p : SortedFormula Adjacent (Fin.cases sort types)) : SortedFormula Adjacent types
  | ex {n} {types : Fin n → Srt} (sort : Srt)
      (p : SortedFormula Adjacent (Fin.cases sort types)) : SortedFormula Adjacent types

namespace SortedFormula

variable {Srt : Type u} {Adjacent : Srt → Srt → Prop}

/-- Renaming preserves the assigned sort of every free slot. -/
def rename : {n m : Nat} → {types : Fin n → Srt} → {targetTypes : Fin m → Srt} →
    (formula : SortedFormula Adjacent types) → (slots : Fin n → Fin m) →
    (∀ i, targetTypes (slots i) = types i) → SortedFormula Adjacent targetTypes
  | _, _, _, _, .falsity, _, _ => .falsity
  | _, _, _, _, .equal i j same, slots, typed =>
      .equal (slots i) (slots j) ((typed i).trans (same.trans (typed j).symm))
  | _, _, _, _, .member i j next, slots, typed =>
      .member (slots i) (slots j) (typed i ▸ typed j ▸ next)
  | _, _, _, _, .both p q, slots, typed => .both (p.rename slots typed) (q.rename slots typed)
  | _, _, _, _, .either p q, slots, typed => .either (p.rename slots typed) (q.rename slots typed)
  | _, _, _, _, .implies p q, slots, typed => .implies (p.rename slots typed) (q.rename slots typed)
  | _, _, _, _, .all sort p, slots, typed =>
      .all sort (p.rename (Fin.cases 0 (fun i => (slots i).succ)) (by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact typed i))
  | _, _, _, _, .ex sort p, slots, typed =>
      .ex sort (p.rename (Fin.cases 0 (fun i => (slots i).succ)) (by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact typed i))

def weaken {n : Nat} {types : Fin n → Srt} (formula : SortedFormula Adjacent types) (sort : Srt) :
    SortedFormula Adjacent (Fin.cases sort types) := formula.rename Fin.succ (fun _ => rfl)

def erase : {n : Nat} → {types : Fin n → Srt} → SortedFormula Adjacent types → ScopedFormula n
  | _, _, .falsity => .falsity
  | _, _, .equal i j _ => .eqAt i j
  | _, _, .member i j _ => .memAt i j
  | _, _, .both p q => .both p.erase q.erase
  | _, _, .either p q => .either p.erase q.erase
  | _, _, .implies p q => .implies p.erase q.erase
  | _, _, .all _ p => .all p.erase
  | _, _, .ex _ p => .ex p.erase

def Holds {V : Type v} (domain : Srt → V → Prop) (membership : Srt → V → V → Prop) :
    {n : Nat} → {types : Fin n → Srt} → SortedFormula Adjacent types → (Fin n → V) → Prop
  | _, _, .falsity, _ => False
  | _, _, .equal i j _, env => env i = env j
  | _, types, .member i j _, env => membership (types i) (env i) (env j)
  | _, _, .both p q, env => p.Holds domain membership env ∧ q.Holds domain membership env
  | _, _, .either p q, env => p.Holds domain membership env ∨ q.Holds domain membership env
  | _, _, .implies p q, env => p.Holds domain membership env → q.Holds domain membership env
  | _, _, .all sort p, env => ∀ x, domain sort x → p.Holds domain membership (Fin.cases x env)
  | _, _, .ex sort p, env => ∃ x, domain sort x ∧ p.Holds domain membership (Fin.cases x env)

/-- A relation presentation of a sorted isomorphism. Quantifier invariance
uses totality and surjectivity only on the specified domains. -/
structure Isomorphism {V : Type v} {W : Type w}
    (domain : Srt → V → Prop) (membership : Srt → V → V → Prop)
    (targetDomain : Srt → W → Prop) (targetMembership : Srt → W → W → Prop)
    (relates : Srt → V → W → Prop) : Prop where
  total : ∀ sort x, domain sort x → ∃ y, targetDomain sort y ∧ relates sort x y
  onto : ∀ sort y, targetDomain sort y → ∃ x, domain sort x ∧ relates sort x y
  equal : ∀ sort x y x' y', relates sort x x' → relates sort y y' → (x = y ↔ x' = y')
  member : ∀ lower upper, Adjacent lower upper → ∀ x y x' y',
    relates lower x x' → relates upper y y' →
      (membership lower x y ↔ targetMembership lower x' y')

theorem holds_isomorphism {V : Type v} {W : Type w}
    {domain : Srt → V → Prop} {membership : Srt → V → V → Prop}
    {targetDomain : Srt → W → Prop} {targetMembership : Srt → W → W → Prop}
    {relates : Srt → V → W → Prop}
    (iso : Isomorphism (Adjacent := Adjacent) domain membership targetDomain targetMembership relates)
    {n : Nat} {types : Fin n → Srt} (formula : SortedFormula Adjacent types)
    {env : Fin n → V} {target : Fin n → W} (related : ∀ i, relates (types i) (env i) (target i)) :
    formula.Holds domain membership env ↔ formula.Holds targetDomain targetMembership target := by
  induction formula with
  | falsity => rfl
  | equal i j same =>
    exact iso.equal _ _ _ _ _ (related i) (same ▸ related j)
  | member i j next => exact iso.member _ _ next _ _ _ _ (related i) (related j)
  | both p q hp hq => exact and_congr (hp related) (hq related)
  | either p q hp hq => exact or_congr (hp related) (hq related)
  | implies p q hp hq => exact imp_congr (hp related) (hq related)
  | all sort p ih =>
    constructor
    · intro holds y typed
      obtain ⟨x, sourceTyped, edge⟩ := iso.onto sort y typed
      apply (ih (env := Fin.cases x env) (target := Fin.cases y target) ?_).mp (holds x sourceTyped)
      intro i
      cases i using Fin.cases with
      | zero => exact edge
      | succ i => exact related i
    · intro holds x typed
      obtain ⟨y, targetTyped, edge⟩ := iso.total sort x typed
      apply (ih (env := Fin.cases x env) (target := Fin.cases y target) ?_).mpr (holds y targetTyped)
      intro i
      cases i using Fin.cases with
      | zero => exact edge
      | succ i => exact related i
  | ex sort p ih =>
    constructor
    · rintro ⟨x, typed, holds⟩
      obtain ⟨y, targetTyped, edge⟩ := iso.total sort x typed
      refine ⟨y, targetTyped, (ih (env := Fin.cases x env) (target := Fin.cases y target) ?_).mp holds⟩
      intro i
      cases i using Fin.cases with
      | zero => exact edge
      | succ i => exact related i
    · rintro ⟨y, typed, holds⟩
      obtain ⟨x, sourceTyped, edge⟩ := iso.onto sort y typed
      refine ⟨x, sourceTyped, (ih (env := Fin.cases x env) (target := Fin.cases y target) ?_).mpr holds⟩
      intro i
      cases i using Fin.cases with
      | zero => exact edge
      | succ i => exact related i

end SortedFormula
end OpenTuring.Logic.Membership
