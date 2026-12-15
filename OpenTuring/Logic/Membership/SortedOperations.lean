module
public import OpenTuring.Logic.Membership.SortedFormula

/-! Elementary sorted membership formulas. All quantifiers are bounded by
their assigned sort, and the constructors retain the exact adjacency proofs. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.SortedFormula

variable {Srt : Type u} {Adjacent : Srt → Srt → Prop}

def neg {n : Nat} {types : Fin n → Srt} (p : SortedFormula Adjacent types) : SortedFormula Adjacent types :=
  .implies p .falsity

def iff {n : Nat} {types : Fin n → Srt} (p q : SortedFormula Adjacent types) : SortedFormula Adjacent types :=
  .both (.implies p q) (.implies q p)

def pair {n : Nat} {types : Fin n → Srt} (first second output : Fin n)
    (same : types first = types second) (next : Adjacent (types first) (types output)) :
    SortedFormula Adjacent types :=
  .all (types first) (iff (.member 0 output.succ next)
    (.either (.equal 0 first.succ rfl) (.equal 0 second.succ same)))

def singleton {n : Nat} {types : Fin n → Srt} (first output : Fin n)
    (next : Adjacent (types first) (types output)) : SortedFormula Adjacent types :=
  pair first first output rfl next

def orderedPair {n : Nat} {types : Fin n → Srt} (middle : Srt) (first second output : Fin n)
    (same : types first = types second) (next : Adjacent (types first) middle)
    (upper : Adjacent middle (types output)) : SortedFormula Adjacent types :=
  .ex middle (.ex middle (.both
    (pair first.succ.succ first.succ.succ 1 rfl next)
    (.both (pair first.succ.succ second.succ.succ 0 same next)
      (pair 1 0 output.succ.succ rfl upper))))

variable {V : Type v} (domain : Srt → V → Prop) (membership : Srt → V → V → Prop)

def Pair (sort : Srt) (first second output : V) : Prop :=
  ∀ x, domain sort x → (membership sort x output ↔ x = first ∨ x = second)

def OrderedPair (lower middle : Srt) (first second output : V) : Prop :=
  ∃ one, domain middle one ∧ ∃ two, domain middle two ∧
    Pair domain membership lower first first one ∧
    Pair domain membership lower first second two ∧
    Pair domain membership middle one two output

@[simp] theorem holds_neg {n : Nat} {types : Fin n → Srt} (p : SortedFormula Adjacent types) (env : Fin n → V) :
    p.neg.Holds domain membership env ↔ ¬p.Holds domain membership env := Iff.rfl

@[simp] theorem holds_iff {n : Nat} {types : Fin n → Srt} (p q : SortedFormula Adjacent types) (env : Fin n → V) :
    (iff p q).Holds domain membership env ↔ (p.Holds domain membership env ↔ q.Holds domain membership env) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

@[simp] theorem holds_pair {n : Nat} {types : Fin n → Srt} (first second output : Fin n)
    (same : types first = types second) (next : Adjacent (types first) (types output)) (env : Fin n → V) :
    (pair first second output same next).Holds domain membership env ↔
      Pair domain membership (types first) (env first) (env second) (env output) := by
  simp only [pair,Holds,holds_iff,Fin.cases_zero,Fin.cases_succ,Pair]

@[simp] theorem holds_singleton {n : Nat} {types : Fin n → Srt} (first output : Fin n)
    (next : Adjacent (types first) (types output)) (env : Fin n → V) :
    (singleton first output next).Holds domain membership env ↔
      (∀ x, domain (types first) x → (membership (types first) x (env output) ↔ x = env first)) := by
  simp only [singleton,holds_pair,Pair,or_self]

@[simp] theorem holds_orderedPair {n : Nat} {types : Fin n → Srt} (middle : Srt) (first second output : Fin n)
    (same : types first = types second) (next : Adjacent (types first) middle)
    (upper : Adjacent middle (types output)) (env : Fin n → V) :
    (orderedPair middle first second output same next upper).Holds domain membership env ↔
      OrderedPair domain membership (types first) middle (env first) (env second) (env output) := by
  simp only [orderedPair,Holds,pair,holds_iff,Fin.cases_zero,Fin.cases_succ,OrderedPair,Pair]
  rfl

end OpenTuring.Logic.Membership.SortedFormula
