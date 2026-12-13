module
public import OpenTuring.SetTheory.Classes.PairCoding

@[expose] public section

/-! Produce the two object-language projections for a flat ordered pair.
The stage supplies two definable disjoint tags on elements, and a set whose
members are the tagged members of either coordinate. The formulas screen
out extraneous members of a purported code. -/
namespace OpenTuring.SetTheory.Classes.FiniteGame
namespace Tagged

structure UnionCoding {A : Type u} (E : Relation A) where
  tag : Bool → A → A
  formula : Bool → Formula 2
  graphs : ∀ b x y, (formula b).eval E (two x y) ↔ y = tag b x
  disjoint : ∀ {b c x y}, tag b x = tag c y → b = c ∧ x = y
  join : A → A → A
  members : ∀ t x y, E t (join x y) ↔
    (∃ z, E z x ∧ t = tag false z) ∨ ∃ z, E z y ∧ t = tag true z

variable {A : Type u} {E : Relation A}
def neg {n} (p : Formula n) : Formula n := .imp p .bot
def all {n} (p : Formula (n+1)) := neg (.ex (neg p))
def disj {n} (p q : Formula n) := Formula.imp (neg p) q
def equivF {n} (p q : Formula n) := andF (.imp p q) (.imp q p)
private theorem all_eval {n} (p : Formula (n+1)) (v : Fin n → A) :
    (all p).eval E v ↔ ∀ x, p.eval E (Fin.cases x v) := by
  classical
  simp [all, neg, Formula.eval]
private theorem disj_eval {n} (p q : Formula n) (v : Fin n → A) :
    (disj p q).eval E v ↔ p.eval E v ∨ q.eval E v := by
  classical
  change (¬_ → _) ↔ _
  by_cases h : p.eval E v <;> simp [h]
private theorem equiv_eval {n} (p q : Formula n) (v : Fin n → A) :
    (equivF p q).eval E v ↔ (p.eval E v ↔ q.eval E v) := by
  rw [equivF, and_eval]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩
def atomAt {n} (p : Formula 2) (x y : Fin n) := p.rename (two x y)
private theorem atom_eval {n} (p : Formula 2) (x y : Fin n) (v : Fin n → A) :
    (atomAt p x y).eval E v ↔ p.eval E (two (v x) (v y)) := by
  rw [atomAt, Formula.rename_eval]
  have eq : v ∘ two x y = two (v x) (v y) := by funext i; cases i using Fin.cases <;> rfl
  rw [eq]

variable (C : UnionCoding E)
def wellFormed : Formula 2 :=
  all (.imp (.mem 0 1) (.ex (disj (atomAt (C.formula false) 0 1) (atomAt (C.formula true) 0 1))))
def coordinate (b : Bool) : Formula 2 :=
  all (equivF (.mem 0 2) (.ex (andF (.mem 0 2) (atomAt (C.formula b) 1 0))))
private theorem formed_iff (c x : A) : (wellFormed C).eval E (two c x) ↔
    ∀ t, E t c → ∃ z, t = C.tag false z ∨ t = C.tag true z := by
  simp only [wellFormed, all_eval, Formula.eval, disj_eval, atom_eval, C.graphs]
  rfl
private theorem coordinate_iff (b : Bool) (c x : A) : (coordinate C b).eval E (two c x) ↔
    ∀ z, E z x ↔ E (C.tag b z) c := by
  simp only [coordinate, all_eval, equiv_eval, Formula.eval, and_eval, atom_eval, C.graphs]
  change (∀ z, E z x ↔ ∃ t, E t c ∧ t = C.tag b z) ↔ _
  simp

private theorem tag0 (z x y : A) : E (C.tag false z) (C.join x y) ↔ E z x := by
  rw [C.members]
  constructor
  · rintro (⟨w,hw,h⟩|⟨w,_,h⟩)
    · exact (C.disjoint h).2 ▸ hw
    · exact Bool.noConfusion (C.disjoint h).1
  · intro h; exact Or.inl ⟨z,h,rfl⟩
private theorem tag1 (z x y : A) : E (C.tag true z) (C.join x y) ↔ E z y := by
  rw [C.members]
  constructor
  · rintro (⟨w,_,h⟩|⟨w,hw,h⟩)
    · exact Bool.noConfusion (C.disjoint h).1
    · exact (C.disjoint h).2 ▸ hw
  · intro h; exact Or.inr ⟨z,h,rfl⟩

def pairing (ext : Extensional E) : PairCoding E where
  pair := C.join
  injective {x y u v} h := by
    constructor
    · exact ext (fun z => ((tag0 C z x y).symm.trans (h ▸ tag0 C z u v)))
    · exact ext (fun z => ((tag1 C z x y).symm.trans (h ▸ tag1 C z u v)))
  left := andF (wellFormed C) (coordinate C false)
  right := coordinate C true
  graphs c x y := by
    rw [and_eval, formed_iff, coordinate_iff, coordinate_iff]
    constructor
    · rintro ⟨⟨formed,left⟩,right⟩
      apply ext
      intro t
      rw [C.members]
      constructor
      · intro tc
        obtain ⟨z,rfl|rfl⟩ := formed t tc
        · exact Or.inl ⟨z,(left z).mpr tc,rfl⟩
        · exact Or.inr ⟨z,(right z).mpr tc,rfl⟩
      · rintro (⟨z,zx,rfl⟩|⟨z,zy,rfl⟩)
        · exact (left z).mp zx
        · exact (right z).mp zy
    · rintro rfl
      refine ⟨⟨?_,fun z => (tag0 C z x y).symm⟩,fun z => (tag1 C z x y).symm⟩
      intro t ht
      rcases (C.members ..).mp ht with ⟨z,_,h⟩|⟨z,_,h⟩
      · exact ⟨z,Or.inl h⟩
      · exact ⟨z,Or.inr h⟩

end Tagged
end OpenTuring.SetTheory.Classes.FiniteGame
