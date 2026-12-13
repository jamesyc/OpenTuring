module
public import Init

@[expose] public section

/-! Finite-round back-and-forth for the equality-free membership language.
The game positions may carry arbitrarily many pairs. Only the tuple named by
the current formula needs to persist when a quantifier is played. -/
namespace OpenTuring.SetTheory.Classes.FiniteGame

inductive Formula : Nat → Type where
  | mem {n} (i j : Fin n) : Formula n
  | bot {n} : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | ex {n} (p : Formula (n+1)) : Formula n
  deriving Inhabited

def Formula.eval {A : Type u} (E : A → A → Prop) :
    {n : Nat} → Formula n → (Fin n → A) → Prop
  | _, .mem i j, v => E (v i) (v j)
  | _, .bot, _ => False
  | _, .imp p q, v => p.eval E v → q.eval E v
  | _, .ex p, v => ∃ a, p.eval E (Fin.cases a v)

def Formula.rank : {n : Nat} → Formula n → Nat
  | _, .mem .. | _, .bot => 0
  | _, .imp p q => max p.rank q.rank
  | _, .ex p => p.rank + 1

abbrev Relation (A : Type u) := A → A → Prop

def Extends {A} (r s : Relation A) := ∀ ⦃x y⦄, r x y → s x y

/-- A lower round retains every old pair while answering one challenge. -/
structure Layers {A : Type u} {P : Type v} (E : Relation A) (pairs : P → Relation A) where
  good : Nat → P → Prop
  atom : ∀ {d p a b c e}, good d p → pairs p a b → pairs p c e → (E a c ↔ E b e)
  forth : ∀ {d p}, good (d+1) p → ∀ x,
    ∃ q y, good d q ∧ Extends (pairs p) (pairs q) ∧ pairs q x y
  back : ∀ {d p}, good (d+1) p → ∀ y,
    ∃ q x, good d q ∧ Extends (pairs p) (pairs q) ∧ pairs q x y

variable {A : Type u} {P : Type v} {E : Relation A} {pairs : P → Relation A}

private theorem extendTuple {r s : Relation A} {n} {v w : Fin n → A} {x y : A}
    (inc : Extends r s) (h : ∀ i, r (v i) (w i)) (xy : s x y) :
    ∀ i, s (Fin.cases x v i) (Fin.cases y w i) :=
  Fin.cases xy (fun i => inc (h i))

theorem Layers.agree (L : Layers E pairs) {n} (φ : Formula n) {d p}
    (depth : φ.rank ≤ d) (good : L.good d p) {v w : Fin n → A}
    (h : ∀ i, pairs p (v i) (w i)) : φ.eval E v ↔ φ.eval E w := by
  induction φ generalizing d p with
  | mem i j => exact L.atom good (h i) (h j)
  | bot => rfl
  | imp a b ai bi =>
    change (a.eval E v → b.eval E v) ↔ (a.eval E w → b.eval E w)
    obtain ⟨da, db⟩ := Nat.max_le.mp depth
    rw [ai da good h, bi db good h]
  | ex a ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ depth)
    | succ d =>
      have da : a.rank ≤ d := Nat.le_of_succ_le_succ depth
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨q, y, g, inc, xy⟩ := L.forth good x
        exact ⟨y, (ih da g (extendTuple inc h xy)).mp hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨q, x, g, inc, xy⟩ := L.back good y
        exact ⟨x, (ih da g (extendTuple inc h xy)).mpr hy⟩

def two {A : Type u} (x y : A) : Fin 2 → A := Fin.cases x (fun _ => y)

/-- Each pair of graph edges can be observed together at any specified depth. -/
def Covered (L : Layers E pairs) (g : Relation A) :=
  ∀ ⦃x y z w⦄, g x y → g z w → ∀ d, ∃ p, L.good d p ∧ pairs p x y ∧ pairs p z w

theorem Covered.binary {L : Layers E pairs} {g : Relation A} (cover : Covered L g)
    {a b c e} (ab : g a b) (ce : g c e) (φ : Formula 2) :
    φ.eval E (two a c) ↔ φ.eval E (two b e) := by
  obtain ⟨p, good, h₁, h₂⟩ := cover ab ce φ.rank
  exact L.agree φ (Nat.le_refl _) good (Fin.cases h₁ fun _ => h₂)

def Extensional (E : Relation A) := ∀ ⦃x y⦄, (∀ z, E z x ↔ E z y) → x = y

/-- One additional move recovers equality even though there is no equality
atom. Extensionality is needed only for this step. -/
theorem Covered.equality {L : Layers E pairs} {g : Relation A} (cover : Covered L g)
    (ext : Extensional E) {a b c e} (ab : g a b) (ce : g c e) : a = c ↔ b = e := by
  obtain ⟨p, good, h₁, h₂⟩ := cover ab ce 1
  constructor
  · rintro rfl
    apply ext
    intro y
    obtain ⟨q, x, low, inc, xy⟩ := L.back good y
    exact (L.atom low xy (inc h₁)).symm.trans (L.atom low xy (inc h₂))
  · rintro rfl
    apply ext
    intro x
    obtain ⟨q, y, low, inc, xy⟩ := L.forth good x
    exact (L.atom low xy (inc h₁)).trans (L.atom low xy (inc h₂)).symm

/-- Witnessing the two edges by raw tokens before choosing their common
position allows this lemma to be used even if projection identifies tokens. -/
theorem cover_of_tokens {T : Type w} (J : T → Prop) (token : T → Relation A)
    (inside : T → P → Prop) (L : Layers E pairs)
    (project : ∀ {t p x y}, inside t p → token t x y → pairs p x y)
    (directed : ∀ {s t}, J s → J t → ∀ d, ∃ p, L.good d p ∧ inside s p ∧ inside t p) :
    Covered L (fun x y => ∃ t, J t ∧ token t x y) := by
  rintro _ _ _ _ ⟨s, js, se⟩ ⟨t, jt, te⟩ d
  obtain ⟨p, good, sp, tp⟩ := directed js jt d
  exact ⟨p, good, project sp se, project tp te⟩

end OpenTuring.SetTheory.Classes.FiniteGame
