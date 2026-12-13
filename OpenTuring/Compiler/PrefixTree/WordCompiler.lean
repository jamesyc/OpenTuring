module
public import OpenTuring.Compiler.PrefixTree.Properties

/-! Compile ordered word alternatives without changing their selector order.
Unlike the labelled tree representation, a terminal word participates in the
choice at its original first-occurrence position. A singleton word is emitted
as a straight line. The bounded entry point requires a proved depth bound;
the ordinary entry point computes a sufficient bound itself. -/
@[expose] public section
namespace OpenTuring.Compiler.Source.PrefixTree

variable {Key : Type u} {Code : Type v} [BEq Key] [LawfulBEq Key]

/-- Distinct optional heads, including termination, in first-occurrence order. -/
def wordKeys (words : List (List Key)) : List (Option Key) :=
  (words.map List.head?).eraseDups

/-- Tails of the alternatives selected by one optional head. -/
def wordTails (key : Option Key) (words : List (List Key)) : List (List Key) :=
  (words.filter fun word => word.head? == key).map List.tail

theorem wordKey_mem {words : List (List Key)} {key : Option Key}
    (selected : key ∈ wordKeys words) : ∃ word ∈ words, word.head? = key := by
  exact List.mem_map.mp (List.mem_eraseDups.mp selected)

theorem wordTail_mem {words : List (List Key)} {key : Key} {word : List Key}
    (listed : word ∈ wordTails (some key) words) : key :: word ∈ words := by
  obtain ⟨xs, choice, tail⟩ := List.mem_map.mp listed
  obtain ⟨member, head⟩ := List.mem_filter.mp choice
  have token : xs.head? = some key := beq_iff_eq.mp head
  cases xs with
  | nil => simp at token
  | cons first rest =>
    have same : first = key := Option.some.inj token
    subst first
    exact tail ▸ member

theorem wordTails_fit {words : List (List Key)} {fuel : Nat}
    (enough : ∀ word ∈ words, word.length < fuel + 1) (key : Key) :
    ∀ word ∈ wordTails (some key) words, word.length < fuel := by
  intro word member
  have bound := enough (key :: word) (wordTail_mem member)
  simp only [List.length_cons] at bound
  omega

/-- Compile with a proved depth bound including the terminal node. A nonempty
input needs positive fuel even when every word is empty. This keeps terminal
selection independent of the chosen sufficient bound. -/
def compileWordsWithin (emit : Key → Code)
    (choose : List (Option Key) → (Option Key → List Code) → List Code) :
    (fuel : Nat) → (words : List (List Key)) →
    (enough : ∀ word ∈ words, word.length < fuel) → List Code
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, [word], _ => word.map emit
  | fuel + 1, first :: second :: rest, enough =>
    let words := first :: second :: rest
    choose (wordKeys words) fun key => match key with
      | none => []
      | some token => emit token :: compileWordsWithin emit choose fuel (wordTails (some token) words)
          (wordTails_fit enough token)

@[simp] theorem compileWordsWithin_zero (emit : Key → Code)
    (choose : List (Option Key) → (Option Key → List Code) → List Code)
    (words : List (List Key)) (enough : ∀ word ∈ words, word.length < 0) :
    compileWordsWithin emit choose 0 words enough = [] := rfl

@[simp] theorem compileWordsWithin_nil (emit : Key → Code)
    (choose : List (Option Key) → (Option Key → List Code) → List Code)
    (fuel : Nat) (enough : ∀ word ∈ ([] : List (List Key)), word.length < fuel + 1) :
    compileWordsWithin emit choose (fuel + 1) [] enough = [] := rfl

@[simp] theorem compileWordsWithin_singleton (emit : Key → Code)
    (choose : List (Option Key) → (Option Key → List Code) → List Code)
    (fuel : Nat) (word : List Key) (enough : ∀ row ∈ [word], row.length < fuel + 1) :
    compileWordsWithin emit choose (fuel + 1) [word] enough = word.map emit := rfl

theorem compileWordsWithin_branch (emit : Key → Code)
    (choose : List (Option Key) → (Option Key → List Code) → List Code)
    (fuel : Nat) (first second : List Key) (rest : List (List Key))
    (enough : ∀ word ∈ first :: second :: rest, word.length < fuel + 1) :
    compileWordsWithin emit choose (fuel + 1) (first :: second :: rest) enough =
      choose (wordKeys (first :: second :: rest)) (fun key => match key with
        | none => []
        | some token => emit token :: compileWordsWithin emit choose fuel
            (wordTails (some token) (first :: second :: rest)) (wordTails_fit enough token)) := rfl

/-- Any two sufficient bounds produce exactly the same code, including the
choice callback at a terminal shared by several input alternatives. -/
theorem compileWordsWithin_fuel_independent (emit : Key → Code)
    (choose : List (Option Key) → (Option Key → List Code) → List Code)
    (fuel other : Nat) (words : List (List Key))
    (enough : ∀ word ∈ words, word.length < fuel)
    (otherEnough : ∀ word ∈ words, word.length < other) :
    compileWordsWithin emit choose fuel words enough =
      compileWordsWithin emit choose other words otherEnough := by
  induction fuel generalizing other words with
  | zero =>
    have empty : words = [] := by
      cases words with
      | nil => rfl
      | cons word rest => exact (Nat.not_lt_zero _ (enough word List.mem_cons_self)).elim
    subst words
    cases other <;> rfl
  | succ fuel ih =>
    cases other with
    | zero =>
      have empty : words = [] := by
        cases words with
        | nil => rfl
        | cons word rest => exact (Nat.not_lt_zero _ (otherEnough word List.mem_cons_self)).elim
      subst words
      rfl
    | succ other =>
      cases words with
      | nil => rfl
      | cons first rest =>
        cases rest with
        | nil => rfl
        | cons second rest =>
          simp only [compileWordsWithin]
          congr 1
          funext key
          cases key with
          | none => rfl
          | some token =>
            exact congrArg (emit token :: ·)
              (ih other _ (wordTails_fit enough token) (wordTails_fit otherEnough token))

/-- A computable bound, derived from the generic prefix-tree depth bound. -/
def wordFuel (words : List (List Key)) : Nat :=
  sufficientFuel (words.map fun word => (word, ()))

omit [BEq Key] [LawfulBEq Key] in
theorem wordFuel_sufficient (words : List (List Key)) :
    ∀ word ∈ words, word.length < wordFuel words := by
  intro word member
  exact length_lt_sufficientFuel _ (word, ()) (List.mem_map.mpr ⟨word, member, rfl⟩)

/-- Compile arbitrary finite alternatives with preserved terminal/branch order
and singleton optimization. No fuel or validation proof is needed from callers. -/
def compileWords (emit : Key → Code)
    (choose : List (Option Key) → (Option Key → List Code) → List Code)
    (words : List (List Key)) : List Code :=
  compileWordsWithin emit choose (wordFuel words) words (wordFuel_sufficient words)

end OpenTuring.Compiler.Source.PrefixTree
