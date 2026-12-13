module
public import OpenTuring.Calculus.SevenHead.Standard.HistoryRules
@[expose] public section
/-! # Derivation trees for the seven-head calculus

Every derivation tree yields a numeric history accepted by
`OpenTuring.Calculus.SevenHead.Codes.ExactHistory`. Both forms use the same formula codes,
connective heads and restricted propositional axiom. -/
namespace OpenTuring.Calculus.SevenHead

open OpenTuring.Encoding.Pairing
open OpenTuring.Calculus.SevenHead.Codes

def pair (a b : Nat) : Nat := Cantor.pair a b

def wim (a b : Nat) := 4 * pair a b
def wel (a b : Nat) := 4 * pair a b + 1
def wal (a b : Nat) := 4 * pair b a + 2
def weq (a b : Nat) := 4 * pair a b + 3
def wn (a : Nat) := wim a 1
def wa (a b : Nat) := wn (wim a (wn b))
def wex (a b : Nat) := wn (wal a (wn b))
def iffCode (a b : Nat) := wa (wim a b) (wim b a)

def head1 (d h : Nat) := wim (wex d (wal d h)) h
def head2 (d a h : Nat) := wim (wal d (wal a h)) (wal a (wal d h))
def head3 (h d a : Nat) := wim (wel h d) (wim (weq h a) (wel a d))
def head4 (h d a : Nat) := wim (weq h d) (wim (wel a h) (wel a d))
def head5 (d h : Nat) := wex d (weq h d)
def head6 (d a h : Nat) := wim (wal d a) (wim (wal d (wim a h)) (wal d h))
def rho8 (a b c u : Nat) := wim (wim (wim c u) a) (wim (wim a c) (wim b c))

def eqVac (a b c : Nat) := wim (weq a b) (wal c (weq a b))
def memVac (a b c : Nat) := wim (wel a b) (wal c (wel a b))
def bundle (a b c : Nat) := negativeMatrixGateCode c b a


inductive Derivation : Nat → Type where
  | mp {a b} : Derivation a → Derivation (wim a b) → Derivation b
  | all (a) {b} : Derivation b → Derivation (wal a b)
  | h1 (d h) : Derivation (head1 d h)
  | h2 (d a h) : Derivation (head2 d a h)
  | h3 (h d a) : Derivation (head3 h d a)
  | h4 (h d a) : Derivation (head4 h d a)
  | h5 (d h) : Derivation (head5 d h)
  | h6 (d a h) : Derivation (head6 d a h)
  | r8 (a b c u) : u ≤ a → Derivation (rho8 a b c u)
  | gate (a b c) : c ≠ a → c ≠ b → Derivation (bundle a b c)

theorem pair_bounds (a b : Nat) : a ≤ pair a b ∧ b ≤ pair a b :=
  ⟨Cantor.left_le a b, Cantor.right_le a b⟩

theorem wim_bounds (a b : Nat) : a ≤ wim a b ∧ b ≤ wim a b := by
  have h := pair_bounds a b
  simp only [wim]
  omega

theorem wel_bounds (a b : Nat) : a < wel a b ∧ b < wel a b := by
  have h := pair_bounds a b
  simp only [wel]
  omega

theorem wn_strict (a : Nat) : a < wn a := by
  have h := pair_bounds a 1
  simp only [wn, wim]
  omega

/-! ## Trees give accepted histories -/

/-- Every derivation tree yields a history accepted by the machine's checker. -/
theorem Derivation.provable {n : Nat} (d : Derivation n) : ExactProvable n := by
  induction d with
  | mp _ _ ih₁ ih₂ => exact HistoryRules.proved_mp ih₁ ih₂
  | all a _ ih => exact HistoryRules.proved_gen a ih
  | h1 d h =>
    exact HistoryRules.proved_axiom (Or.inr ⟨0, d, h, 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩)
  | h2 d a h =>
    exact HistoryRules.proved_axiom (Or.inr ⟨a, d, h, 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)
  | h3 h d a =>
    exact HistoryRules.proved_axiom (Or.inr ⟨a, d, h, 0, (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  | h4 h d a =>
    exact HistoryRules.proved_axiom (Or.inr ⟨a, d, h, 0, (Or.inr (Or.inr (Or.inl rfl)))⟩)
  | h5 d h =>
    exact HistoryRules.proved_axiom (Or.inr ⟨0, d, h, 0, (Or.inr (Or.inl rfl))⟩)
  | h6 d a h =>
    exact HistoryRules.proved_axiom (Or.inr ⟨a, d, h, 0, (Or.inl rfl)⟩)
  | r8 a b c u hu =>
    exact HistoryRules.proved_axiom (Or.inr ⟨b, a, c, u, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩)))))))⟩)
  | gate a b c hca hcb =>
    exact HistoryRules.proved_axiom (Or.inr ⟨c, b, a, 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcb, hca, rfl⟩)))))))⟩)

end OpenTuring.Calculus.SevenHead
