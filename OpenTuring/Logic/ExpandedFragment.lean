module
public import OpenTuring.Logic.Expanded

/-! The conjunction, negation and existential fragment of expanded membership logic. -/
open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

variable {V : Type v}

/-- A classical presentation using conjunction, negation and existential
binding. These are the three forcing clauses used below. -/
inductive Fragment (V : Type v) where
  | bot
  | eq (a b : Argument V)
  | mem (a b : Argument V)
  | order (a b : Argument V)
  | and (a b : Fragment V)
  | neg (body : Fragment V)
  | ex (body : Fragment V)

def Fragment.bound : Fragment V → Nat → Prop
  | .bot, _ => True
  | .eq x y,n | .mem x y,n | .order x y,n => x.bound n ∧ y.bound n
  | .and f g,n => f.bound n ∧ g.bound n
  | .neg f,n => f.bound n
  | .ex f,n => f.bound (n+1)

def Fragment.eval (E G : V → V → Prop) : Fragment V → (Nat → V) → Prop
  | .bot, _ => False
  | .eq a b,s => a.value id s = b.value id s
  | .mem a b,s => E (a.value id s) (b.value id s)
  | .order a b,s => G (a.value id s) (b.value id s)
  | .and a b,s => a.eval E G s ∧ b.eval E G s
  | .neg a,s => ¬a.eval E G s
  | .ex a,s => ∃ x, a.eval E G (pushValue s x)

def Formula.fragment : Formula V → Fragment V
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem a b => .mem a b
  | .order a b => .order a b
  | .and a b => .and a.fragment b.fragment
  | .or a b => .neg (.and (.neg a.fragment) (.neg b.fragment))
  | .imp a b => .neg (.and a.fragment (.neg b.fragment))
  | .all f => .neg (.ex (.neg f.fragment))
  | .ex f => .ex f.fragment

theorem fragment_scope (p : Formula V) {n : Nat} (h : Bound p n) : p.fragment.bound n := by
  induction p generalizing n with
  | bot | eq | mem | order => exact h
  | and a b ia ib | or a b ia ib | imp a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all p i | ex p i => exact i h

theorem fragment_eval (E G : V → V → Prop) (p : Formula V) (env : Nat → V) :
    p.fragment.eval E G env ↔ eval E G id p env := by
  classical
  induction p generalizing env with
  | bot | eq | mem | order => rfl
  | and a b ia ib => exact and_congr (ia env) (ib env)
  | or a b ia ib =>
    simp only [Formula.fragment,Fragment.eval,eval,ia,ib]
    exact ⟨fun h => Classical.byContradiction fun no => h ⟨fun ha => no (Or.inl ha),fun hb => no (Or.inr hb)⟩,
      fun h no => h.elim no.1 no.2⟩
  | imp a b ia ib =>
    simp only [Formula.fragment,Fragment.eval,eval,ia,ib]
    exact ⟨fun h ha => Classical.byContradiction fun no => h ⟨ha,no⟩,fun h h' => h'.2 (h h'.1)⟩
  | all p ih =>
    simp only [Formula.fragment,Fragment.eval,eval,ih]
    exact ⟨fun h x => Classical.byContradiction fun no => h ⟨x,no⟩,
      fun h ⟨x,no⟩ => no (h x)⟩
  | ex p ih => exact exists_congr fun x => ih (pushValue env x)

end OpenTuring.Logic.FirstOrder.Expanded
