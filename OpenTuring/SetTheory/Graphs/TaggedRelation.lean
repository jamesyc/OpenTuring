module
public import OpenTuring.SetTheory.Graphs.TruthMap
public import Mathlib.Order.Preorder.Finite

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory.Graph

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def relationTag (i : Nat) : V := (zfContext (V := V)).numeral i

theorem tag_mem_iff {i j : Nat} : (relationTag i : V) ∈ (relationTag j : V) ↔ i < j := by
  let N := zfContext (V := V)
  constructor
  · intro h
    obtain ⟨k,hk,eq⟩ := (N.mem_numeral _ _).mp h
    have same := N.numeral_injective eq
    exact same ▸ hk
  · intro h
    exact (N.mem_numeral _ _).mpr ⟨i,h,rfl⟩

theorem tag_injective : Function.Injective (relationTag (V := V)) :=
  fun _ _ eq => (zfContext (V := V)).numeral_injective eq

/-- A finite family of relations is encoded in the first coordinate.
A constant tuple for every tag ensures that every tag is seen by the map. -/
def TaggedRelation {labels n : Nat} (R : Fin labels → V → Prop) (p : V) : Prop :=
  ∃ tag : Fin labels, kpair.π₁ p = relationTag tag.val ∧
    (R tag (kpair.π₂ p) ∨ kpair.π₂ p = tupleCode (fun _ : Fin n => relationTag tag.val))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem exists_fin_definable {m : Nat} (R : Fin m → V → Prop)
    (each : ∀ i, ℒₛₑₜ-predicate (R i)) : ℒₛₑₜ-predicate (fun x => ∃ i, R i x) := by
  induction m with
  | zero =>
    apply (show ℒₛₑₜ-predicate (fun _ : V => False) by definability).of_iff
    intro v
    exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,False.elim⟩
  | succ m ih =>
    have tail := ih (fun i => R i.succ) (fun i => each i.succ)
    apply (FFL.FirstOrder.Language.Definable.or (each 0) tail).of_iff
    intro v
    symm
    constructor
    · rintro (h | ⟨i,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨i.succ,h⟩
    · intro h
      obtain ⟨i,hi⟩ := h
      refine Fin.cases ?_ (fun j => ?_) i hi
      · exact Or.inl
      · exact fun hj => Or.inr ⟨j,hj⟩

theorem taggedRelation_definable {labels n : Nat} (R : Fin labels → V → Prop)
    (each : ∀ i, ℒₛₑₜ-predicate (R i)) : ℒₛₑₜ-predicate (TaggedRelation (n := n) R) := by
  unfold TaggedRelation
  apply exists_fin_definable
  intro i
  have proof := each i
  definability

namespace RelationalSelfMap

variable {labels n : Nat} {R : Fin labels → V → Prop} {N j : V}
  (map : RelationalSelfMap N (n + 1) (TaggedRelation (n := n) R) j)
  (inN : ∀ i : Fin labels, relationTag i.val ∈ N)

include map inN in
theorem tag_fixed (i : Fin labels) : ⟨relationTag i.val,relationTag i.val⟩ₖ ∈ j := by
  classical
  have values (k : Fin labels) : ∃ l : Fin labels, ⟨relationTag k.val,relationTag l.val⟩ₖ ∈ j := by
    obtain ⟨y,read,_⟩ := exists_unique_of_mem_function map.function (relationTag k.val) (inN k)
    let x : Fin (n+1) → V := fun _ => relationTag k.val
    let z : Fin (n+1) → V := fun _ => y
    have dummy : TaggedRelation (n := n) R (tupleCode x) := by
      exact ⟨k,by simp [tupleCode,x],Or.inr (by simp [tupleCode,x])⟩
    obtain ⟨l,same,_⟩ := map.relation x z (fun _ => inN k) dummy (fun _ => read)
    have eq : y = relationTag l.val := by simpa [tupleCode,z] using same
    exact ⟨l,eq ▸ read⟩
  let f (k : Fin labels) := Classical.choose (values k)
  have reads (k : Fin labels) : ⟨relationTag k.val,relationTag (f k).val⟩ₖ ∈ j :=
    Classical.choose_spec (values k)
  have monotone : StrictMono f := by
    intro a b ab
    exact tag_mem_iff.mp (map.member _ _ _ _ (reads a) (reads b) (tag_mem_iff.mpr ab))
  have fixed := monotone.apply_eq (x := i)
  simpa only [fixed] using reads i

include map inN in
theorem preserves_tagged (tag : Fin labels) (x y : Fin n → V)
    (inside : ∀ i, x i ∈ N) (relation : R tag (tupleCode x))
    (reads : ∀ i, ⟨x i,y i⟩ₖ ∈ j) :
    R tag (tupleCode y) := by
  let source : Fin (n + 1) → V := Fin.cases (relationTag tag.val) x
  let target : Fin (n + 1) → V := Fin.cases (relationTag tag.val) y
  have original : TaggedRelation (n := n) R (tupleCode source) := by
    exact ⟨tag,by simp [tupleCode,source],Or.inl (by simpa [tupleCode,source] using relation)⟩
  have typed : ∀ i, source i ∈ N := Fin.forall_fin_succ.mpr ⟨inN tag,inside⟩
  have graph : ∀ i, ⟨source i,target i⟩ₖ ∈ j :=
    Fin.forall_fin_succ.mpr ⟨map.tag_fixed inN tag,reads⟩
  obtain ⟨label,same,evidence⟩ := map.relation source target typed original graph
  have labelEq : tag = label := Fin.ext (tag_injective (by simpa [tupleCode,target] using same))
  subst label
  rcases evidence with correct | dummy
  · simpa [tupleCode,target] using correct
  · have eq : y = fun _ => relationTag tag.val :=
      tupleCode_injective (by simpa [tupleCode,target] using dummy)
    have sameTuples : x = y := by
      funext i
      have r := reads i
      have yi : y i = relationTag tag.val := congrFun eq i
      rw [yi]
      exact map.injective _ _ _ (yi ▸ r) (map.tag_fixed inN tag)
    exact sameTuples ▸ relation

end RelationalSelfMap
end OpenTuring.SetTheory.Graph
