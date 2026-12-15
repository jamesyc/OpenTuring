module
public import OpenTuring.SetTheory.Supported.Paths

/-! Removing the least point of a path and appending the resulting tail
to a lower path.  The lower path is recovered by deleting that tail. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def pathTail (p : V) : V := p \ ({pathMinimum p} : V)

theorem mem_pathTail (p x : V) : x ∈ pathTail p ↔ x ∈ p ∧ x ≠ pathMinimum p := by
  simp only [pathTail, mem_sdiff_iff, mem_singleton_iff]

theorem PathAt.of_maximum {p a : V} (path : Path p) (member : a ∈ p)
    (greatest : ∀ x ∈ p, x ⊆ a) : PathAt p a := by
  refine ⟨path, SetTheory.subset_antisymm ?_ (subset_sUnion_of_mem member)⟩
  intro x inUnion
  obtain ⟨y, yIn, xIn⟩ := mem_sUnion_iff.mp inUnion
  exact greatest y yIn x xIn

theorem PathAt.tail {p a : V} (path : PathAt p a) (nonempty : IsNonempty (pathTail p)) :
    PathAt (pathTail p) a := by
  obtain ⟨x, xIn⟩ := nonempty.nonempty
  have xInfo := (mem_pathTail p x).mp xIn
  have populated : IsNonempty p := ⟨x, xInfo.1⟩
  have minimum := path.1.minimum_spec populated
  have maximum : a ∈ p := path.2 ▸ path.1.type_member populated
  have distinct : a ≠ pathMinimum p := by
    intro same
    apply xInfo.2
    exact SetTheory.subset_antisymm (same ▸ path.member_subset xInfo.1) (minimum.2 x xInfo.1)
  apply PathAt.of_maximum path.1.difference ((mem_pathTail p a).mpr ⟨maximum, distinct⟩)
  exact fun y member => path.member_subset ((mem_pathTail p y).mp member).1

theorem tail_complement {p : V} (minimum : pathMinimum p ∈ p) :
    p \ pathTail p = ({pathMinimum p} : V) := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_sdiff_iff, mem_pathTail, mem_singleton_iff]
  constructor
  · intro member
    by_contra unequal
    exact member.2 ⟨member.1, unequal⟩
  · intro same
    exact ⟨same.symm ▸ minimum, fun member => member.2 same⟩

theorem separated_union_recovers {p q : V} (separate : ∀ x ∈ p, x ∉ q) : (p ∪ q) \ q = p := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_sdiff_iff, mem_union_iff]
  exact ⟨fun member => member.1.resolve_right member.2,
    fun member => ⟨.inl member, separate x member⟩⟩

theorem lower_path_separated {source parent gamma alpha : V}
    (low : PathAt source gamma) (high : PathAt parent alpha) (nonempty : IsNonempty (pathTail parent))
    (below : gamma ∈ pathMinimum (pathTail parent)) :
    ∀ x ∈ source, x ∉ pathTail parent := by
  have tail := high.tail nonempty
  have minimum := tail.1.minimum_spec nonempty
  intro x sourceMember tailMember
  have gammaBelow : gamma ∈ x := minimum.2 x tailMember gamma below
  exact mem_irrefl gamma (low.member_subset sourceMember gamma gammaBelow)

theorem coordinate_path {source parent gamma alpha : V}
    (low : PathAt source gamma) (high : PathAt parent alpha) (nonempty : IsNonempty (pathTail parent))
    (below : gamma ∈ pathMinimum (pathTail parent)) :
    PathAt (source ∪ pathTail parent) alpha := by
  have tail := high.tail nonempty
  have minimum := tail.1.minimum_spec nonempty
  have belowTop : gamma ∈ alpha := tail.member_subset minimum.1 gamma below
  exact low.union_below tail (high.ordinal.transitive gamma belowTop)

theorem coordinate_path_recovers {source parent gamma alpha : V}
    (low : PathAt source gamma) (high : PathAt parent alpha) (nonempty : IsNonempty (pathTail parent))
    (below : gamma ∈ pathMinimum (pathTail parent)) :
    (source ∪ pathTail parent) \ pathTail parent = source :=
  separated_union_recovers (lower_path_separated low high nonempty below)

theorem coordinate_path_differs {source parent gamma alpha : V}
    (low : PathAt source gamma) (high : PathAt parent alpha) (nonempty : IsNonempty (pathTail parent))
    (below : gamma ∈ pathMinimum (pathTail parent)) (different : gamma ≠ pathMinimum parent) :
    source ∪ pathTail parent ≠ parent := by
  intro same
  obtain ⟨x, xIn⟩ := nonempty.nonempty
  have populated : IsNonempty parent := ⟨x, ((mem_pathTail parent x).mp xIn).1⟩
  have minimum := high.1.minimum_spec populated
  have recovered := congrArg (fun p : V => p \ pathTail parent) same
  rw [coordinate_path_recovers low high nonempty below, tail_complement minimum.1] at recovered
  apply different
  have height := congrArg pathType recovered
  rw [low.2] at height
  simpa [pathType] using height

end OpenTuring.SetTheory.Supported
