module
public import OpenTuring.SetTheory.Order.FiniteOrdinalMaxima
public import OpenTuring.SetTheory.Order.ClosedPoolOperations

/-! Model-finite paths of proper ordinal types.  The type is their
represented union, and the minimum is their represented intersection. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Path (p : V) : Prop := InternallyFinite p ∧ ∀ a ∈ p, IsOrdinal a ∧ a ≠ 0

noncomputable def pathType (p : V) : V := ⋃ˢ p
noncomputable def pathMinimum (p : V) : V := ⋂ˢ p

def PathAt (p a : V) : Prop := Path p ∧ pathType p = a

theorem path_defined : ℒₛₑₜ-predicate[V] (Path : V → Prop) := by
  let finiteDef := internallyFinite_defined (V := V)
  unfold Path
  definability

theorem pathAt_defined : ℒₛₑₜ-relation[V] (PathAt : V → V → Prop) := by
  let pathDef := path_defined (V := V)
  unfold PathAt pathType
  definability

namespace Path

theorem empty : Path (∅ : V) :=
  ⟨InternallyFinite.empty, fun _ member => (not_mem_empty member).elim⟩

theorem ordinal {p : V} (path : Path p) : IsOrdinal (pathType p) :=
  IsOrdinal.sUnion (fun a member => (path.2 a member).1)

theorem member_subset {p a : V} (_path : Path p) (member : a ∈ p) : a ⊆ pathType p :=
  subset_sUnion_of_mem member

theorem type_member {p : V} (path : Path p) (populated : IsNonempty p) : pathType p ∈ p :=
  finite_ordinals_union_member path.1 (fun a member => (path.2 a member).1) populated

theorem type_zero_iff {p : V} (path : Path p) : pathType p = 0 ↔ p = ∅ := by
  constructor
  · intro zero
    rcases eq_empty_or_isNonempty p with empty | populated
    · exact empty
    · exact ((path.2 _ (path.type_member populated)).2 zero).elim
  · intro empty
    simp [empty, pathType, zero_def]

theorem insert {p a : V} (path : Path p) (ordinal : IsOrdinal a) (proper : a ≠ 0) :
    Path (Insert.insert a p) := by
  refine ⟨path.1.insert a, ?_⟩
  intro x member
  rcases mem_insert.mp member with same | old
  · exact same.symm ▸ ⟨ordinal, proper⟩
  · exact path.2 x old

theorem union {p q : V} (first : Path p) (second : Path q) : Path (p ∪ q) :=
  ⟨first.1.union second.1, fun x member =>
    (mem_union_iff.mp member).elim (first.2 x) (second.2 x)⟩

theorem difference {p q : V} (path : Path p) : Path (p \ q) :=
  ⟨path.1.mono (fun _ member => (mem_sdiff_iff.mp member).1),
    fun x member => path.2 x (mem_sdiff_iff.mp member).1⟩

theorem minimum_spec {p : V} (path : Path p) (populated : IsNonempty p) :
    pathMinimum p ∈ p ∧ ∀ a ∈ p, pathMinimum p ⊆ a := by
  obtain ⟨m, member, least⟩ := ordinals_minimum (fun a ha => (path.2 a ha).1) populated
  have same : pathMinimum p = m := by
    apply SetTheory.subset_antisymm
    · intro x inIntersection
      exact (mem_sInter_iff.mp inIntersection).2 m member
    · intro x xIn
      exact mem_sInter_iff.mpr ⟨populated, fun a aIn => least a aIn x xIn⟩
  exact same.symm ▸ ⟨member, least⟩

theorem in_closedPool {order : DefinableGlobalWellOrder V} {pool p : V}
    (closed : ClosedPool order pool) (path : Path p) (inside : p ⊆ pool) : p ∈ pool :=
  closed.finite path.1 inside

end Path

namespace PathAt

theorem empty : PathAt (∅ : V) 0 := ⟨Path.empty, by simp [pathType, zero_def]⟩

theorem ordinal {p a : V} (path : PathAt p a) : IsOrdinal a := path.2 ▸ path.1.ordinal

theorem member_subset {p a x : V} (path : PathAt p a) (member : x ∈ p) : x ⊆ a :=
  path.2 ▸ path.1.member_subset member

theorem type_member {p a : V} (path : PathAt p a) (proper : a ≠ 0) : a ∈ p := by
  rcases eq_empty_or_isNonempty p with empty | populated
  · have zero : pathType p = 0 := path.1.type_zero_iff.mpr empty
    exact (proper (path.2.symm.trans zero)).elim
  · exact path.2 ▸ path.1.type_member populated

theorem below_new {p a b : V} (path : PathAt p a) (above : a ∈ b) : b ∉ p := by
  intro member
  exact mem_irrefl a (path.member_subset member a above)

theorem raise {p a b : V} (path : PathAt p a) (ordinal : IsOrdinal b) (above : a ∈ b) :
    PathAt (insert b p) b := by
  have proper : b ≠ 0 := fun zero => not_mem_empty (by simpa only [zero, zero_def] using above)
  refine ⟨path.1.insert ordinal proper, ?_⟩
  apply mem_ext_iff.mpr
  intro x
  change x ∈ (⋃ˢ insert b p) ↔ x ∈ b
  rw [sUnion_insert, mem_union_iff]
  constructor
  · exact fun member => member.elim id
      (fun old => ordinal.transitive a above x (path.2 ▸ old))
  · exact Or.inl

theorem raise_delete {p a b : V} (path : PathAt p a) (above : a ∈ b) :
    (insert b p) \ ({b} : V) = p := by
  apply mem_ext_iff.mpr
  intro x
  simp only [mem_sdiff_iff, mem_insert, mem_singleton_iff]
  constructor
  · exact fun member => member.1.resolve_left member.2
  · intro member
    exact ⟨.inr member, fun same => path.below_new above (same ▸ member)⟩

theorem raise_injective {p q a b : V} (first : PathAt p a) (second : PathAt q a)
    (above : a ∈ b) (same : insert b p = insert b q) : p = q := by
  have deleted := congrArg (fun r : V => r \ ({b} : V)) same
  rwa [first.raise_delete above, second.raise_delete above] at deleted

theorem union_below {p q a b : V} (first : PathAt p a) (second : PathAt q b) (below : a ⊆ b) :
    PathAt (p ∪ q) b := by
  refine ⟨first.1.union second.1, ?_⟩
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro member
    obtain ⟨u, uIn, xIn⟩ := mem_sUnion_iff.mp member
    rcases mem_union_iff.mp uIn with old | new
    · exact below x (first.member_subset old x xIn)
    · exact second.member_subset new x xIn
  · intro member
    have inUnion : x ∈ pathType q := second.2.symm ▸ member
    obtain ⟨u, uIn, xIn⟩ := mem_sUnion_iff.mp inUnion
    exact mem_sUnion_iff.mpr ⟨u, mem_union_iff.mpr (.inr uIn), xIn⟩

theorem in_closedPool {order : DefinableGlobalWellOrder V} {pool p a : V}
    (closed : ClosedPool order pool) (path : PathAt p a) (index : a ∈ pool) : p ∈ pool := by
  apply path.1.in_closedPool closed
  intro x member
  let _ := (path.1.2 x member).1
  let _ := path.ordinal
  rcases IsOrdinal.subset_iff.mp (path.member_subset member) with same | earlier
  · exact same.symm ▸ index
  · exact closed.transitive.transitive a index x earlier

end PathAt
end OpenTuring.SetTheory.Supported
