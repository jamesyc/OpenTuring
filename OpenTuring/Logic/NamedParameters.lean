module
public import OpenTuring.Logic.Expanded

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring

namespace OpenTuring.Logic.FirstOrder.Expanded

universe u v
variable {Name : Type u} {V : Type v}

def Argument.names : Argument Name → List Name
  | .variable _ => []
  | .named x => [x]

def Formula.names : Formula Name → List Name
  | .bot => []
  | .eq x y | .mem x y | .order x y => x.names ++ y.names
  | .and p q | .or p q | .imp p q => p.names ++ q.names
  | .all p | .ex p => p.names

def Argument.lower (slot : Name → Nat) (n : Nat) : Argument Name → Nat
  | .variable i => i
  | .named v => n + slot v

/-- Place the finitely many names in parameter slots above the live
variables. This translation interprets the extra order as empty. -/
def Formula.lower (slot : Name → Nat) (n : Nat) : Formula Name → OpenTuring.Logic.Membership.Formula
  | .bot => .bot
  | .eq x y => .eq (x.lower slot n) (y.lower slot n)
  | .mem x y => .mem (x.lower slot n) (y.lower slot n)
  | .order _ _ => .bot
  | .and p q => .and (p.lower slot n) (q.lower slot n)
  | .or p q => .or (p.lower slot n) (q.lower slot n)
  | .imp p q => .imp (p.lower slot n) (q.lower slot n)
  | .all p => .all (p.lower slot (n + 1))
  | .ex p => .ex (p.lower slot (n + 1))

private theorem argument_scope {slot : Name → Nat} {n m : Nat} {x : Argument Name}
    (h : x.bound n) (places : ∀v ∈ x.names, slot v < m) : x.lower slot n < m + n := by
  cases x with
  | «variable» i => exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
  | named v =>
    have chosen := places v (List.mem_singleton.mpr rfl)
    change n + slot v < m + n
    omega

theorem lower_scope (slot : Name → Nat) (p : Formula Name) {n m : Nat}
    (h : Bound p n) (places : ∀v ∈ p.names, slot v < m) : OpenTuring.Logic.Membership.Bound (p.lower slot n) (m + n) := by
  induction p generalizing n with
  | bot | order => trivial
  | eq x y | mem x y =>
    exact ⟨argument_scope h.1 (fun v hm => places v (List.mem_append_left _ hm)),
      argument_scope h.2 (fun v hm => places v (List.mem_append_right _ hm))⟩
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    exact ⟨ihp h.1 (fun v hm => places v (List.mem_append_left _ hm)),
      ihq h.2 (fun v hm => places v (List.mem_append_right _ hm))⟩
  | all p ih | ex p ih =>
    exact ih h places

private theorem argument_value (interpret : Name → V) {slot : Name → Nat} {n : Nat} {x : Argument Name} {orig translated : Nat → V}
    (h : x.bound n) (variables : ∀ i, i < n → translated i = orig i)
    (names : ∀ v ∈ x.names, translated (n + slot v) = interpret v) :
    translated (x.lower slot n) = x.value interpret orig := by
  cases x with
  | «variable» i => exact variables i h
  | named v => exact names v (List.mem_singleton.mpr rfl)

theorem lower_eval (E : V → V → Prop) (interpret : Name → V) (slot : Name → Nat) (p : Formula Name) {n : Nat}
    (h : Bound p n) (orig translated : Nat → V)
    (variables : ∀ i, i < n → translated i = orig i)
    (names : ∀ v ∈ p.names, translated (n + slot v) = interpret v) :
    OpenTuring.Logic.Membership.eval E (p.lower slot n) translated ↔ eval E (fun _ _ => False) interpret p orig := by
  induction p generalizing n orig translated with
  | bot | order => exact Iff.rfl
  | eq x y | mem x y =>
    have first := argument_value interpret h.1 variables (fun v hm => names v (List.mem_append_left _ hm))
    have second := argument_value interpret h.2 variables (fun v hm => names v (List.mem_append_right _ hm))
    simp only [Formula.lower, OpenTuring.Logic.Membership.eval, eval, first, second]
  | and p q ip iq | or p q ip iq | imp p q ip iq =>
    have first := ip h.1 orig translated variables (fun v hm => names v (List.mem_append_left _ hm))
    have next := iq h.2 orig translated variables (fun v hm => names v (List.mem_append_right _ hm))
    simp only [Formula.lower, OpenTuring.Logic.Membership.eval, eval, first, next]
  | all p ih =>
    apply forall_congr'
    intro x
    apply ih h
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => exact variables i (by omega)
    · intro v hm
      rw [show n + 1 + slot v = n + slot v + 1 by omega]
      exact names v hm
  | ex p ih =>
    apply exists_congr
    intro x
    apply ih h
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => exact variables i (by omega)
    · intro v hm
      rw [show n + 1 + slot v = n + slot v + 1 by omega]
      exact names v hm

noncomputable def slot (names : List Name) (x : Name) : Nat := by
  classical
  exact if h : x ∈ names then Classical.choose (List.mem_iff_getElem.mp h) else 0

theorem slot_value {names : List Name} {x : Name} (h : x ∈ names) :
    ∃ inside : slot names x < names.length, names[slot names x]'inside = x := by
  unfold slot
  rw [dite_eq_left h]
  exact Classical.choose_spec (List.mem_iff_getElem.mp h)

private def extra (names : List Name) (default : Name) : Nat → Name :=
  fun i => names[i]?.getD default

theorem lower_binary (E : V → V → Prop) {R : V → V → Prop}
    (definition : Binary E (fun _ _ => False) R) (default : V) :
    ∃ (n : Nat) (φ : OpenTuring.Logic.Membership.Formula) (constants : Nat → V),
      OpenTuring.Logic.Membership.Bound φ (n + 2) ∧ ∀ x y,
        OpenTuring.Logic.Membership.eval E φ (pushValue (pushValue constants y) x) ↔ R x y := by
  obtain ⟨p, scope, meaning⟩ := definition
  let names := p.names
  let extraValues := extra names default
  refine ⟨names.length, p.lower (slot names) 2, extraValues, ?_, fun x y => ?_⟩
  · exact lower_scope (slot names) p scope (fun _ present => (slot_value present).choose)
  · let assignment := pushValue (pushValue extraValues y) x
    refine (lower_eval E id (slot names) p scope assignment assignment (fun _ _ => rfl) ?_).trans
      (meaning assignment)
    intro v hv
    obtain ⟨inside, get⟩ := slot_value hv
    rw [show 2 + slot names v = slot names v + 1 + 1 by omega]
    change names[slot names v]?.getD default = v
    rw [List.getElem?_eq_getElem inside, get]
    rfl

end OpenTuring.Logic.FirstOrder.Expanded
