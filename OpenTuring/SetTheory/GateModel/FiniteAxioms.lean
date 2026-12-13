module
public import OpenTuring.Logic.Membership

/-! Finite membership axioms used by the direct hull interpretation. -/

@[expose] public section
namespace OpenTuring.GateModel.Direct
open OpenTuring.Logic.Membership

universe u
variable {α : Type u}

/-- A minimal member, with all quantifiers interpreted in the same structure. -/
def HasMinimalMember (mem : α → α → Prop) (A : α) : Prop :=
  ∃ x, mem x A ∧ ∀ z, mem z x → ¬mem z A

def OpenFoundation (mem : α → α → Prop) : Prop :=
  ∀ A w, mem w A → HasMinimalMember mem A

def Foundation (mem : α → α → Prop) : Prop :=
  ∀ A, (∃ w, mem w A) → HasMinimalMember mem A

/-- Opening the nonemptiness witness is pure logic, and uses no choice. -/
theorem openFoundation_iff_foundation (mem : α → α → Prop) :
    OpenFoundation mem ↔ Foundation mem := by
  constructor
  · intro h A hw
    rcases hw with ⟨w, hw⟩
    exact h A w hw
  · intro h A w hw
    exact h A ⟨w, hw⟩

def BinaryIntersection (mem : α → α → Prop) : Prop :=
  ∀ A B, ∃ S, ∀ x, mem x S ↔ mem x A ∧ mem x B

/-- The native atom `E` is kept as a separate relation here.  Replacing it by
ordinary equality would silently change the source axiom. -/
def ExtensionalityBridge (mem nativeE : α → α → Prop) : Prop :=
  ∀ x y, (∀ z, mem z x ↔ mem z y) → ¬nativeE x y

/-- The open Foundation matrix, with explicit free indices `a` and `w`. -/
def foundationMatrix (a w : Nat) : Formula :=
  .imp (.mem w a)
    (.ex (.and (.mem 0 (a + 1))
      (.all (.imp (.mem 0 1) (Neg (.mem 0 (a + 2)))))))

theorem eval_foundationMatrix (mem : α → α → Prop) (s : Nat → α)
    (a w : Nat) :
    eval mem (foundationMatrix a w) s ↔
      (mem (s w) (s a) → HasMinimalMember mem (s a)) := by
  rfl

def foundationSentence : Formula := .all (.all (foundationMatrix 1 0))

theorem foundationSentence_closed : Closed foundationSentence := by
  exact (checkBound_sound foundationSentence 0).mp (by decide)

theorem eval_foundationSentence (mem : α → α → Prop) (s : Nat → α) :
    eval mem foundationSentence s ↔ Foundation mem := by
  exact openFoundation_iff_foundation mem

/-- A binary-intersection matrix over the two indicated free variables. -/
def intersectionMatrix (a b : Nat) : Formula :=
  .ex (.all (sourceIff (.mem 0 1)
    (.and (.mem 0 (a + 2)) (.mem 0 (b + 2)))))

def intersectionSentence : Formula := .all (.all (intersectionMatrix 1 0))

theorem intersectionSentence_closed : Closed intersectionSentence := by
  exact (checkBound_sound intersectionSentence 0).mp (by decide)

theorem eval_intersectionMatrix (mem : α → α → Prop) (s : Nat → α)
    (a b : Nat) :
    eval mem (intersectionMatrix a b) s ↔
      ∃ S, ∀ x, mem x S ↔ mem x (s a) ∧ mem x (s b) := by
  simp only [intersectionMatrix, sourceIff, eval, pushValue, Nat.add_succ,
    Nat.add_zero, and_imp]
  constructor
  · rintro ⟨S, h⟩
    exact ⟨S, fun x => ⟨(h x).1, fun hx => (h x).2 hx.1 hx.2⟩⟩
  · rintro ⟨S, h⟩
    exact ⟨S, fun x => ⟨(h x).mp, fun hx hy => (h x).mpr ⟨hx, hy⟩⟩⟩

theorem eval_intersectionSentence (mem : α → α → Prop) (s : Nat → α) :
    eval mem intersectionSentence s ↔ BinaryIntersection mem := by
  simp only [intersectionSentence, eval, eval_intersectionMatrix, pushValue,
    BinaryIntersection]

end OpenTuring.GateModel.Direct
