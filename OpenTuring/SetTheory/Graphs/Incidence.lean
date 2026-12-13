module
public import OpenTuring.SetTheory.Graphs.ModelAnchor
public import OpenTuring.SetTheory.Graphs.ModelMarkers
public import OpenTuring.SetTheory.Graphs.TupleCode

/-! A directed graph presentation of one relation of fixed finite arity.
The relation may itself talk about internally finite syntax and assignments. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

inductive Vertex (V : Type u) (arity : Nat)
  | point (x : V)
  | copy (position : Fin arity) (x : V)
  | tuple (code : V)
  | marker (index : V)
  | anchor (index : V)

namespace Vertex
variable {V : Type} {arity : Nat}

def kind : Vertex V arity → Option Nat
  | .point _ => some 0
  | .copy i _ => some (i.val + 1)
  | .tuple _ => some (arity + 1)
  | _ => none

variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Valid (N h : V) (relation : V → Prop) : Vertex V arity → Prop
  | .point x => x ∈ N
  | .copy _ x => x ∈ N
  | .tuple p => p ∈ tupleSpace N arity ∧ relation p
  | .marker n => n ∈ (ω : V)
  | .anchor p => p ∈ blockDomain h

def Edge (h : V) : Vertex V arity → Vertex V arity → Prop
  | .point x, .point y => x ∈ y
  | .point x, .copy _ y => x = y
  | .copy _ x, .point y => x = y
  | .copy i x, .copy j y => i = j ∧ x ≠ y
  | .tuple p, .copy i y => tupleEntry i p = y
  | .marker n, .marker m => MarkerEdge n m
  | .marker n, v => ∃ s, kind v = some s ∧
      (n = ((2 * s + 2 : Nat) : V) ∨ n = ((2 * s + 3 : Nat) : V))
  | .anchor p, .anchor q => TopLt (blockBase h) (blockBase h) BlockLt p q
  | .anchor p, .marker _ => p = blockBase h
  | _, _ => False

theorem edge_loopless (h : V) (v : Vertex V arity) : ¬Edge h v v := by
  cases v with
  | point x => exact mem_irrefl x
  | copy i x => exact fun e => e.2 rfl
  | tuple p => exact id
  | marker n => exact marker_loopless n
  | anchor p =>
    rintro ⟨hp, rfl | ⟨_, less⟩⟩
    · exact mem_irrefl _ hp
    · exact blockLt_loopless p less

private theorem labels_unique (s t : Nat) :
    ((((2*s+2 : Nat) : V) = ((2*t+2 : Nat) : V) ∨
       ((2*s+2 : Nat) : V) = ((2*t+3 : Nat) : V)) ∧
     (((2*s+3 : Nat) : V) = ((2*t+2 : Nat) : V) ∨
       ((2*s+3 : Nat) : V) = ((2*t+3 : Nat) : V))) ↔ s = t := by
  simp only [natCast_injective.eq_iff]
  omega

private theorem markers_no_common (s : Nat) (z : V) :
    ¬(MarkerEdge ((2*s+2 : Nat) : V) z ∧ MarkerEdge ((2*s+3 : Nat) : V) z) := by
  rintro ⟨first, second⟩
  have firstNZ : ((2*s+2 : Nat) : V) ≠ 0 := by
    intro eq
    have wrong : 2*s+2 = 0 := natCast_injective eq
    omega
  have secondNZ : ((2*s+3 : Nat) : V) ≠ 0 := by
    intro eq
    have wrong : 2*s+3 = 0 := natCast_injective eq
    omega
  have p := first.resolve_right fun h => firstNZ h.1
  have q := second.resolve_right fun h => secondNZ h.1
  have wrong := natCast_injective (succ_inj.mp (p.symm.trans q))
  omega

/-- Two consecutive markers distinguish every non-marker sort. -/
theorem common_markers (h : V) (s : Nat) (v : Vertex V arity) :
    (Edge h (.marker ((2*s+2 : Nat) : V)) v ∧
      Edge h (.marker ((2*s+3 : Nat) : V)) v) ↔ kind v = some s := by
  cases v with
  | marker z => exact ⟨fun e => (markers_no_common s z e).elim, fun e => by cases e⟩
  | anchor p => simp [Edge, kind]
  | point x => simpa [Edge, kind, eq_comm] using labels_unique (V := V) s 0
  | copy i x => simpa [Edge, kind, eq_comm] using labels_unique (V := V) s (i.val + 1)
  | tuple p => simpa [Edge, kind, eq_comm] using labels_unique (V := V) s (arity + 1)

theorem outgoing {n : Nat} (N h : V) (relation : V → Prop)
    (v : Vertex V (n + 1)) (hv : Valid N h relation v) :
    ∃ w, Valid N h relation w ∧ Edge h v w := by
  cases v with
  | point x => exact ⟨.copy 0 x, hv, rfl⟩
  | copy i x => exact ⟨.point x, hv, rfl⟩
  | tuple p =>
    obtain ⟨values, inside, rfl⟩ := mem_tupleSpace hv.1
    exact ⟨.copy 0 (values 0), inside 0, tupleEntry_code values 0⟩
  | marker i => exact ⟨.marker (succ i), ω_succ_closed hv, .inl rfl⟩
  | anchor p =>
    rcases mem_insert.mp hv with rfl | before
    · exact ⟨.marker 0, zero_mem_ω, rfl⟩
    · exact ⟨.anchor (blockBase h), RepeatedAnchor.top_in_domain, before, .inl rfl⟩

end Vertex
end OpenTuring.SetTheory.Graph
