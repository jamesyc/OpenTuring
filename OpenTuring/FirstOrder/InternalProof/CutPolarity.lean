module
public import OpenTuring.FirstOrder.InternalProof.SequentRules

/-! A polarity convention for symmetric internal cut reduction. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- The relational, truth, conjunction, and universal heads. -/
def Positive (p : V) : Prop :=
  π₁ (p-1) = 0 ∨ π₁ (p-1) = 2 ∨ π₁ (p-1) = 4 ∨ π₁ (p-1) = 6

instance positive_defined : ℒₒᵣ-predicate (Positive (V := V)) := by
  unfold Positive
  definability

@[simp] theorem positive_rel (k R ts : V) : Positive (^rel k R ts) := by
  simp [Positive,qqRel]

@[simp] theorem positive_nrel (k R ts : V) : ¬Positive (^nrel k R ts) := by
  simp [Positive,qqNRel]

@[simp] theorem positive_verum : Positive (^⊤ : V) := by simp [Positive,qqVerum]

@[simp] theorem positive_falsum : ¬Positive (^⊥ : V) := by simp [Positive,qqFalsum]

@[simp] theorem positive_and (p q : V) : Positive (p ^⋏ q) := by simp [Positive,qqAnd]

@[simp] theorem positive_or (p q : V) : ¬Positive (p ^⋎ q) := by simp [Positive,qqOr]

@[simp] theorem positive_all (p : V) : Positive (^∀ p) := by simp [Positive,qqAll]

@[simp] theorem positive_exs (p : V) : ¬Positive (^∃ p) := by simp [Positive,qqExs]

theorem positive_neg_iff {p : V} (formed : IsUFormula L p) :
    Positive (neg L p) ↔ ¬Positive p := by
  rcases formed.case with
    (⟨k,R,ts,symbol,args,rfl⟩ | ⟨k,R,ts,symbol,args,rfl⟩ | rfl | rfl |
      ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  · simp [symbol,args]
  · simp [symbol,args]
  · simp
  · simp
  · simp [hp,hq]
  · simp [hp,hq]
  · simp [hp]
  · simp [hp]

theorem positive_shift_iff {p : V} (formed : IsUFormula L p) :
    Positive (shift L p) ↔ Positive p := by
  rcases formed.case with
    (⟨k,R,ts,symbol,args,rfl⟩ | ⟨k,R,ts,symbol,args,rfl⟩ | rfl | rfl |
      ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  · simp [symbol,args]
  · simp [symbol,args]
  · simp
  · simp
  · simp [hp,hq]
  · simp [hp,hq]
  · simp [hp]
  · simp [hp]

theorem neg_ne_self {p : V} (formed : IsUFormula L p) : neg L p ≠ p := by
  intro eq
  have opposite := positive_neg_iff formed
  rw [eq] at opposite
  exact iff_not_self opposite

end OpenTuring.FirstOrder.InternalProof
