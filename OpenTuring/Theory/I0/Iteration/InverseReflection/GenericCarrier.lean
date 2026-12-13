module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.HullRange
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Interpolation

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open OpenTuring.SetTheory.Forcing OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

section
variable {A C family chart : V} (G : GroundGeneric (freezingPoset A C family) (Refines (extensionOrder (freezingPoset A C family))))

set_option maxHeartbeats 600000 in
/-- Read the old values of the generic function. The three density
requirements give the center and both inclusions of its carrier slice. -/
theorem generic_carrier_range (dense : CarrierRefinement A C family chart)
    (f : Domain E A → Domain E C)
    (records : ∀ a b, f a = b ↔ ∃ p, G.holds p ∧ (⟨a.val,b.val⟩ₖ : V) ∈ p) :
    (∃ a, value chart (f a).val = C) ∧
    (∀ a, ∃ z, value chart (f z).val = (f a).val) ∧
    ∀ a, value chart (f a).val ∈ C → ∃ z, (f z).val = value chart (f a).val := by
  let Q := freezingPoset A C family
  let O := extensionOrder Q
  have defR : ℒₛₑₜ-relation[V] (Refines O) := by unfold Refines; definability
  obtain ⟨center,left,right⟩ := dense
  let named (v p : V) := ∃ a ∈ A, ∃ b ∈ C, (⟨a,b⟩ₖ : V) ∈ p ∧ value chart b = v
  have namedDef (v : V) : ℒₛₑₜ-predicate[V] (named v) := by unfold named; definability
  have isValue {v p : V} (hp : G.holds p) (h : named v p) : ∃ a, value chart (f a).val = v := by
    obtain ⟨x,hx,b,hb,edge,law⟩ := h
    let a : Domain E A := ⟨x,hx⟩
    have eq := (records a ⟨b,hb⟩).mpr ⟨p,hp,edge⟩
    exact ⟨a,(congrArg (fun t : Domain E C => value chart t.val) eq).trans law⟩
  constructor
  · obtain ⟨p,hp,ok⟩ := G.meets_predicate (named C) (namedDef C) fun q hq => by
      obtain ⟨t,ht,sub,result⟩ := center q hq
      exact ⟨t,ht,extensionOrder_iff.mpr ⟨ht,hq,sub⟩,result⟩
    exact isValue hp ok
  constructor
  · intro a
    obtain ⟨p,hp,hit⟩ := (records a (f a)).mp rfl
    obtain ⟨q,hq,ok⟩ := G.meets_below defR (extensionOrder_refl Q) (named (f a).val) (namedDef _) hp (fun r hr rp => by
      obtain ⟨t,ht,sub,ok⟩ := left r hr _ _ ((extensionOrder_iff.mp rp).2.2 _ hit)
      exact ⟨t,ht,extensionOrder_iff.mpr ⟨ht,hr,sub⟩,ok⟩) (extensionOrder_trans Q)
    exact isValue hq ok
  · intro a inside
    obtain ⟨p,hp,hit⟩ := (records a (f a)).mp rfl
    let v := value chart (f a).val
    let seen (t : V) := ∃ z ∈ A, (⟨z,v⟩ₖ : V) ∈ t
    have seenDef (u : V) : ℒₛₑₜ-predicate[V] (fun t => ∃ z ∈ A, (⟨z,u⟩ₖ : V) ∈ t) := by definability
    obtain ⟨q,hq,z,hz,ok⟩ := G.meets_below defR (extensionOrder_refl Q) seen (seenDef v) hp
      (fun r hr rp => by
        obtain ⟨t,ht,sub,found⟩ := right r hr _ _ ((extensionOrder_iff.mp rp).2.2 _ hit) inside
        exact ⟨t,ht,extensionOrder_iff.mpr ⟨ht,hr,sub⟩,found⟩) (extensionOrder_trans Q)
    let point : Domain E A := ⟨z,hz⟩
    let result : Domain E C := ⟨v,inside⟩
    have edgeEq : f point = result := (records point result).mpr ⟨q,hq,ok⟩
    exact ⟨point,congrArg (fun t : Domain E C => t.val) edgeEq⟩

theorem generic_mem_iff (functions : ∀ k ∈ family, k ∈ C ^ A)
    (member : ∀ k ∈ family, ∀ x ∈ A, ∀ y ∈ A, x ∈ y ↔ value k x ∈ value k y)
    (f : Domain E A → Domain E C) (records : ∀ a b, f a = b ↔ ∃ p, G.holds p ∧ (⟨a.val,b.val⟩ₖ : V) ∈ p)
    (x y : Domain E A) : x.val ∈ y.val ↔ (f x).val ∈ (f y).val := by
  obtain ⟨p,hp,px⟩ := (records x _).mp rfl
  obtain ⟨q,hq,qy⟩ := (records y _).mp rfl
  obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
  obtain ⟨k,hk,inc⟩ := (mem_freezingPoset.mp (G.condition r hr)).2.2
  letI := IsFunction.of_mem (functions k hk)
  have l := value_of_entry (inc _ ((extensionOrder_iff.mp rp).2.2 _ px))
  have b := value_of_entry (inc _ ((extensionOrder_iff.mp rq).2.2 _ qy))
  have cmp := member k hk x.val x.property y.val y.property
  rwa [l,b] at cmp

end
end OpenTuring.Theory.I0.Iteration.InverseReflection
