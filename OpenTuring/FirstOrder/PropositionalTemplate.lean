module
public import OpenTuring.FirstOrder.PropositionalProof

/-! Finite propositional proof templates with numbered atomic slots.
The Boolean checker compares only this small first-order data type. Its
proof constructor then instantiates the slots with arbitrary first-order
formulas, including formulas containing quantifiers or free variables. -/
@[expose] public section
namespace OpenTuring.FirstOrder.PropositionalTemplate
open FFL FFL.FirstOrder

inductive Formula where
  | atom : Nat → Formula
  | natom : Nat → Formula
  | top | bot
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula
def neg : Formula → Formula
  | .atom i => .natom i
  | .natom i => .atom i
  | .top => .bot
  | .bot => .top
  | .and p q => .or p.neg q.neg
  | .or p q => .and p.neg q.neg

def implies (p q : Formula) : Formula := .or p.neg q
def iff (p q : Formula) : Formula := .and (p.implies q) (q.implies p)

def meaning {L : Language} (atoms : Nat → Proposition L) : Formula → Proposition L
  | .atom i => atoms i
  | .natom i => ∼atoms i
  | .top => ⊤
  | .bot => ⊥
  | .and p q => meaning atoms p ⋏ meaning atoms q
  | .or p q => meaning atoms p ⋎ meaning atoms q

@[simp] theorem meaning_neg {L : Language} (atoms : Nat → Proposition L) (p : Formula) :
    meaning atoms p.neg = ∼meaning atoms p := by
  induction p <;> simp [meaning,neg, *]

@[simp] theorem meaning_implies {L : Language} (atoms : Nat → Proposition L) (p q : Formula) :
    meaning atoms (p.implies q) = (meaning atoms p 🡒 meaning atoms q) := by
  simp [implies,meaning,Semiformula.imp_eq]

@[simp] theorem meaning_iff {L : Language} (atoms : Nat → Proposition L) (p q : Formula) :
    meaning atoms (p.iff q) = (meaning atoms p 🡘 meaning atoms q) := by
  simp [iff,meaning,LogicalConnective.iff]
end Formula

def check : Nat → List Formula → List Formula → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => false
  | fuel + 1, done, p :: pending =>
      if p.neg ∈ done then true
      else match p with
      | .top => true
      | .bot => check fuel done pending
      | .and p q => check fuel done (p :: pending) && check fuel done (q :: pending)
      | .or p q => check fuel done (p :: q :: pending)
      | p => check fuel (p :: done) pending

def context {L : Language} (atoms : Nat → Proposition L) (done pending : List Formula) :
    LK.Sequent L := ((done ++ pending).map (Formula.meaning atoms) : List (Proposition L))

theorem context_cons {L : Language} (atoms : Nat → Proposition L)
    (done pending : List Formula) (p : Formula) :
    context atoms done (p :: pending) = context atoms done pending + ⦃p.meaning atoms⦄ := by
  simp only [context,List.map_append,List.map_cons]
  exact PropositionalProof.context_cons _ _ _

theorem context_move {L : Language} (atoms : Nat → Proposition L)
    (done pending : List Formula) (p : Formula) :
    context atoms (p :: done) pending = context atoms done (p :: pending) := by
  rw [context_cons]
  simp only [context,List.cons_append,List.map_cons,←Multiset.cons_coe,
    ←Multiset.add_atom_eq_cons]

def derive {L : Language} [L.DecidableEq] (atoms : Nat → Proposition L) :
    (fuel : Nat) → (done pending : List Formula) → check fuel done pending = true →
    LK.Derivation (context atoms done pending)
  | 0, _, _, checked => Bool.noConfusion checked
  | _ + 1, _, [], checked => Bool.noConfusion checked
  | fuel + 1, done, p :: pending, checked =>
    if closed : p.neg ∈ done then
      OneSidedLK.close (p.meaning atoms)
        (Multiset.Traversal.ofList ((done ++ p :: pending).map (Formula.meaning atoms)))
        (by
          apply List.mem_map.mpr
          exact ⟨p,List.mem_append_right _ (List.mem_cons_self ..),rfl⟩)
        (by
          apply List.mem_map.mpr
          exact ⟨p.neg,List.mem_append_left _ closed,p.meaning_neg atoms⟩)
    else match p with
    | .top => OneSidedLK.top
        (Multiset.Traversal.ofList ((done ++ Formula.top :: pending).map (Formula.meaning atoms)))
        (by
          apply List.mem_map.mpr
          exact ⟨.top,List.mem_append_right _ (List.mem_cons_self ..),rfl⟩)
    | .bot =>
        ((derive atoms fuel done pending (by simpa [check,closed] using checked)).weakening
          (φ := ⊥)).cast (context_cons atoms done pending .bot).symm
    | .and p q =>
        let checks : check fuel done (p :: pending) = true ∧ check fuel done (q :: pending) = true := by
          simpa [check,closed] using checked
        (LK.Derivation.and (Γ := context atoms done pending)
          (φ := p.meaning atoms) (ψ := q.meaning atoms)
          ((derive atoms fuel done (p :: pending) checks.1).cast (context_cons atoms done pending p))
          ((derive atoms fuel done (q :: pending) checks.2).cast (context_cons atoms done pending q))).cast
            (context_cons atoms done pending (.and p q)).symm
    | .or p q =>
        (LK.Derivation.or (Γ := context atoms done pending)
          (φ := p.meaning atoms) (ψ := q.meaning atoms)
          ((derive atoms fuel done (p :: q :: pending) (by simpa [check,closed] using checked)).cast (by
            rw [context_cons,context_cons]
            abel))).cast (context_cons atoms done pending (.or p q)).symm
    | .atom i => (derive atoms fuel (.atom i :: done) pending (by
        simpa [check,closed] using checked)).cast (context_move atoms done pending (.atom i))
    | .natom i => (derive atoms fuel (.natom i :: done) pending (by
        simpa [check,closed] using checked)).cast (context_move atoms done pending (.natom i))

def build {L : Language} [L.DecidableEq] (atoms : Nat → Proposition L)
    (fuel : Nat) (formulas : List Formula) (checked : check fuel [] formulas = true) :
    LK.Derivation ((formulas.map (Formula.meaning atoms) : List (Proposition L)) :
      Multiset (Proposition L)) :=
  derive atoms fuel [] formulas checked

end OpenTuring.FirstOrder.PropositionalTemplate
