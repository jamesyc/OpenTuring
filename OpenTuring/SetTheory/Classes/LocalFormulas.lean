module
public import OpenTuring.SetTheory.Graphs.FiniteGraphs
public import OpenTuring.SetTheory.Classes.TruthSets
public import OpenTuring.Store

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring

namespace OpenTuring.Logic.FirstOrder

/-- Formulas over a fixed finite set of object variables.
Binding may reuse a variable, as in the model's syntax graph.
The relation algebra uses its three-variable specialization. -/
inductive LocalFormula (arity : Nat := 3) where
  | equal (a b : Fin arity)
  | member (a b : Fin arity)
  | neg (body : LocalFormula arity)
  | conj (left right : LocalFormula arity)
  | bind (index : Fin arity) (body : LocalFormula arity)

namespace LocalFormula

variable {arity : Nat}

def eval {V : Type u} (E : V → V → Prop) (D : V → Prop) : LocalFormula arity → (Fin arity → V) → Prop
  | .equal a b, s => s a = s b
  | .member a b, s => E (s a) (s b)
  | .neg a, s => ¬eval E D a s
  | .conj a b, s => eval E D a s ∧ eval E D b s
  | .bind i p, s => ∃ x, D x ∧ eval E D p (OpenTuring.Store.set s i x)

structure Row where
  tag : Nat
  first : Nat
  second : Nat

def Row.validAt (r : Row) (index : Nat) (arity : Nat := 3) : Prop :=
  (r.tag = 0 ∧ r.first < arity ∧ r.second < arity) ∨
  (r.tag = 1 ∧ r.first < arity ∧ r.second < arity) ∨
  (r.tag = 2 ∧ r.first < index) ∨
  (r.tag = 3 ∧ r.first < index ∧ r.second < index) ∨
  (r.tag = 4 ∧ r.first < arity ∧ r.second < index)

def WellFormed (rows : List Row) (arity : Nat := 3) : Prop :=
  ∀ i, (h : i < rows.length) → rows[i].validAt i arity

def appendRow (rows : List Row) (row : Row) : List Row := rows ++ [row]

theorem wellFormed_append {rows : List Row} {r : Row} (before : WellFormed rows arity)
    (next : r.validAt rows.length arity) : WellFormed (appendRow rows r) arity := by
  intro i bound
  change i < (rows ++ [r]).length at bound
  change (rows ++ [r])[i].validAt i arity
  by_cases earlier : i < rows.length
  · rw [List.getElem_append_left earlier]
    exact before i earlier
  · have current : i = rows.length := by simp at bound; omega
    subst i
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using next

def emit : LocalFormula arity → List Row → List Row
  | .equal a b, rows => appendRow rows ⟨0,a.val,b.val⟩
  | .member a b, rows => appendRow rows ⟨1,a.val,b.val⟩
  | .neg p, rows =>
    let previous := emit p rows
    appendRow previous ⟨2,previous.length - 1,0⟩
  | .conj p q, rows =>
    let before := emit p rows
    let later := emit q before
    appendRow later ⟨3,before.length - 1,later.length - 1⟩
  | .bind i p, rows =>
    let previous := emit p rows
    appendRow previous ⟨4,i.val,previous.length - 1⟩

theorem emit_extensions (p : LocalFormula arity) (base : List Row) :
    ∃ later, p.emit base = base ++ later ∧ 0 < later.length := by
  induction p generalizing base with
  | equal a b => exact ⟨[⟨0,a.val,b.val⟩],rfl,by simp⟩
  | member a b => exact ⟨[⟨1,a.val,b.val⟩],rfl,by simp⟩
  | neg p ih =>
    obtain ⟨middle, previous, positive⟩ := ih base
    exact ⟨middle ++ [⟨2,(p.emit base).length - 1,0⟩],
      by simp [emit,appendRow,← List.append_assoc,← previous],by simp⟩
  | conj p q ip iq =>
    obtain ⟨early,first,_⟩ := ip base
    obtain ⟨late,second,_⟩ := iq (p.emit base)
    exact ⟨early ++ late ++ [⟨3,(p.emit base).length - 1,(q.emit (p.emit base)).length - 1⟩],
      by
        simp only [emit,appendRow]
        rw [second,first]
        simp only [List.append_assoc],by simp <;> omega⟩
  | bind i p ih =>
    obtain ⟨middle, previous, positive⟩ := ih base
    exact ⟨middle ++ [⟨4,i.val,(p.emit base).length - 1⟩],
      by simp [emit,appendRow,← List.append_assoc,← previous],by simp⟩

theorem emit_grows (p : LocalFormula arity) (base : List Row) : base.length < (p.emit base).length := by
  obtain ⟨later,eq,grows⟩ := emit_extensions p base
  simp only [eq,List.length_append]
  omega

theorem emit_wellFormed (p : LocalFormula arity) {base : List Row} (h : WellFormed base arity) : WellFormed (p.emit base) arity := by
  induction p generalizing base with
  | equal a b => exact wellFormed_append h (Or.inl ⟨rfl,a.isLt,b.isLt⟩)
  | member a b => exact wellFormed_append h (Or.inr (Or.inl ⟨rfl,a.isLt,b.isLt⟩))
  | neg p ih =>
    have hLen := emit_grows p base
    exact wellFormed_append (ih h) (Or.inr (Or.inr (Or.inl ⟨rfl,by dsimp only [Row.first,Row.second]; omega⟩)))
  | conj p q ip iq =>
    have first := emit_grows p base
    have second := emit_grows q (p.emit base)
    exact wellFormed_append (iq (ip h)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by dsimp only [Row.first,Row.second]; omega,by dsimp only [Row.first,Row.second]; omega⟩))))
  | bind i p ih =>
    have hLen := emit_grows p base
    exact wellFormed_append (ih h) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,i.isLt,by dsimp only [Row.first,Row.second]; omega⟩))))

end LocalFormula
end OpenTuring.Logic.FirstOrder
