module

public import OpenTuring.Compiler.PrefixTree
public import Init.Data.List.Lemmas
public import Init.Omega

@[expose] public section

namespace OpenTuring.Compiler.Source.PrefixTree

variable {Key : Type u} {Label : Type v} [BEq Key] [LawfulBEq Key]

/-- Reference lookup keeps duplicate labels and their input order. -/
def labelsAt (words : List (List Key × Label)) (word : List Key) : List Label :=
  words.filterMap fun (tokens, label) => if tokens == word then some label else none

/-- Lookup at an exact terminal word follows its keys without dropping intermediate terminals. -/
def lookup : List Key → PrefixTree Key Label → List Label
  | [], .leaf labels | [], .fork labels _ => labels
  | key :: word, .fork _ arms =>
      match arms.find? (fun arm => arm.1 == key) with
      | some (_, next) => lookup word next
      | none => []
  | _, _ => []

omit [LawfulBEq Key] in
@[simp] theorem groups_keys (words : List (List Key × Label)) :
    (groups words).map Prod.fst = headKeys words := by simp [groups, List.map_map, Function.comp_def]

theorem mem_tails {words : List (List Key × Label)} {key : Key} {word : List Key} {label : Label} :
    (word, label) ∈ tails key words ↔ (key :: word, label) ∈ words := by
  induction words with
  | nil => simp [tails]
  | cons entry rest ih =>
    obtain ⟨tokens, tag⟩ := entry
    cases tokens with
    | nil => simpa [tails] using ih
    | cons head tail =>
      by_cases eq : head = key
      · subst head
        simp only [tails, List.filter_cons, List.head?_cons, beq_self_eq_true, ite_true,
          List.map_cons, List.tail_cons, List.mem_cons, Prod.mk.injEq, List.cons.injEq, true_and] at ih ⊢
        exact or_congr Iff.rfl ih
      · have ne : key ≠ head := Ne.symm eq
        simpa [tails, eq, ne] using ih

theorem mem_headKeys {words : List (List Key × Label)} {key : Key} :
    key ∈ headKeys words ↔ ∃ word label, (key :: word, label) ∈ words := by
  simp only [headKeys, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨⟨tokens, label⟩, mem, head⟩
    cases tokens with
    | nil => simp at head
    | cons first tail =>
      simp only [List.head?_cons, Option.some.injEq] at head
      exact ⟨tail, label, head ▸ mem⟩
  · rintro ⟨word, label, mem⟩
    exact ⟨(key :: word, label), mem, rfl⟩

@[simp] theorem labelsAt_tails (words : List (List Key × Label)) (key : Key) (word : List Key) :
    labelsAt (tails key words) word = labelsAt words (key :: word) := by
  induction words with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨tokens, label⟩ := entry
    cases tokens with
    | nil => simpa [tails, labelsAt] using ih
    | cons first tail =>
      by_cases eq : first = key
      · subst first
        have head : tails key ((key :: tail, label) :: rest) = (tail, label) :: tails key rest := by
          simp [tails]
        rw [head]
        simp only [labelsAt] at ih ⊢
        have same : ((key :: tail) == (key :: word)) = (tail == word) := by
          simp only [List.cons_beq_cons, beq_self_eq_true, Bool.true_and]
        simp only [List.filterMap_cons, ih, same]
      · simpa [labelsAt, tails, eq] using ih

private theorem find_arm {Result : Type w} (keys : List Key) (make : Key → Result) (key : Key) :
    ((keys.map fun k => (k, make k)).find? fun arm => arm.1 == key) =
      if key ∈ keys then some (key, make key) else none := by
  classical
  induction keys with
  | nil => simp
  | cons first rest ih =>
    by_cases eq : first = key
    · subst first
      simp
    · simp [eq, Ne.symm eq, ih]

private theorem lookup_build_cons (fuel : Nat) (words : List (List Key × Label))
    (key : Key) (word : List Key) :
    lookup (key :: word) (build (fuel + 1) words) =
      if key ∈ headKeys words then lookup word (build fuel (tails key words)) else [] := by
  classical
  have found := find_arm (headKeys words) (fun key => build fuel (tails key words)) key
  have arms :
      ((groups words).map fun (key, tails) => (key, build fuel tails)).find? (fun arm => arm.1 == key) =
        if key ∈ headKeys words then some (key, build fuel (tails key words)) else none := by
    simpa [groups, List.map_map, Function.comp_def] using found
  cases hg : groups words with
  | nil =>
    have absent : key ∉ headKeys words := by
      have nil : headKeys words = [] := (groups_keys words).symm.trans (by simp [hg])
      simp [nil]
    simp [build, hg, lookup, absent]
  | cons first rest =>
    simp only [build, hg, lookup]
    rw [hg] at arms
    rw [arms]
    by_cases found : key ∈ headKeys words <;> simp [found]

/-- Enough fuel preserves every terminal label, in its original order. -/
theorem lookup_build (fuel : Nat) (words : List (List Key × Label))
    (enough : ∀ entry ∈ words, entry.1.length < fuel) (word : List Key) :
    lookup word (build fuel words) = labelsAt words word := by
  classical
  induction fuel generalizing words word with
  | zero =>
    cases words with
    | nil => cases word <;> rfl
    | cons first rest => exact (Nat.not_lt_zero _ (enough first (by simp))).elim
  | succ fuel ih =>
    cases word with
    | nil =>
      have eq : (words.filterMap fun (tokens, label) => if tokens.isEmpty then some label else none) =
          labelsAt words [] := by
        unfold labelsAt
        congr 1
        funext entry
        rcases entry with ⟨tokens, label⟩
        cases tokens <;> rfl
      unfold build
      cases groups words <;> exact eq
    | cons key word =>
      rw [lookup_build_cons]
      by_cases found : key ∈ headKeys words
      · simp only [found, ite_true]
        rw [ih (tails key words) ?_, labelsAt_tails]
        rintro ⟨tail, label⟩ within
        have h := enough (key :: tail, label) (mem_tails.mp within)
        simp at h
        omega
      · simp only [found, ite_false]
        rw [← labelsAt_tails words key word]
        have noTails : tails key words = [] := by
          cases hn : tails key words with
          | nil => rfl
          | cons entry rest =>
            obtain ⟨tail, label⟩ := entry
            exact (found (mem_headKeys.mpr ⟨tail, label, mem_tails.mp (by simp [hn])⟩)).elim
        simp [noTails, labelsAt]

/-- The maximum word length plus one accounts for the terminal node. -/
def sufficientFuel (words : List (List Key × Label)) : Nat :=
  words.foldl (fun maxLength entry => max maxLength entry.1.length) 0 + 1

omit [BEq Key] [LawfulBEq Key] in
theorem length_lt_sufficientFuel (words : List (List Key × Label)) :
    ∀ entry ∈ words, entry.1.length < sufficientFuel words := by
  have bound (rows : List (List Key × Label)) (seed : Nat) :
      let n := rows.foldl (fun maxLength entry => max maxLength entry.1.length) seed
      seed ≤ n ∧ ∀ entry ∈ rows, entry.1.length ≤ n := by
    induction rows generalizing seed with
    | nil => simp
    | cons first rest ih =>
      obtain ⟨s, others⟩ := ih (max seed first.1.length)
      refine ⟨Nat.le_trans (Nat.le_max_left ..) s, ?_⟩
      intro entry inside
      rcases List.mem_cons.mp inside with rfl | mem
      · exact Nat.le_trans (Nat.le_max_right ..) s
      · exact others _ mem
  intro entry mem
  exact Nat.lt_succ_of_le ((bound words 0).2 entry mem)

theorem lookup_build_sufficient (words : List (List Key × Label)) (word : List Key) :
    lookup word (build (sufficientFuel words) words) = labelsAt words word :=
  lookup_build _ _ (length_lt_sufficientFuel words) _

section FoldMap

variable {K : Type u} {L : Type v} {A : Type (max u w)} {B : Type (max u x)}
variable (f : A → B) (emptyA : A) (emptyB : B)
variable (leafA : List L → A) (leafB : List L → B)
variable (forkA : List L → List (K × A) → A) (forkB : List L → List (K × B) → B)
variable (empty_agrees : f emptyA = emptyB)
variable (leaf_agrees : ∀ labels, f (leafA labels) = leafB labels)
variable (fork_agrees : ∀ labels arms,
  f (forkA labels arms) = forkB labels (arms.map fun arm : K × A => (arm.1, f arm.2)))

include empty_agrees leaf_agrees fork_agrees

-- The arms case uses the three laws through its recursive call to fold_map.
set_option linter.unusedSectionVars false in
mutual

/-- Two interpretations of a prefix tree commute when their node operations commute. -/
theorem fold_map (t : PrefixTree K L) :
    f (t.fold emptyA leafA forkA) = t.fold emptyB leafB forkB := by
  cases t with
  | exhausted => exact empty_agrees
  | leaf labels => exact leaf_agrees labels
  | fork labels arms =>
    simp only [fold, fork_agrees, foldArms_map arms]
termination_by structural t

theorem foldArms_map (arms : List (K × PrefixTree K L)) :
    (foldArms emptyA leafA forkA arms).map (fun arm : K × A => (arm.1, f arm.2)) =
      foldArms emptyB leafB forkB arms := by
  cases arms with
  | nil => rfl
  | cons head rest =>
    rcases head with ⟨key, t⟩
    simp only [foldArms, List.map_cons,
      fold_map t,
      foldArms_map rest]
termination_by structural arms

end

end FoldMap

end OpenTuring.Compiler.Source.PrefixTree
