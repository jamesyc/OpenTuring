module
public import OpenTuring.SetTheory.Supported.TokenSyntax
public import OpenTuring.SetTheory.Supported.PathTails

/-! Raising and deleting one top level of a represented path. These laws
identify the invariant path sorts on which a derivative acts. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def raiseTokenDef : SetTheorySemisentence 3 :=
  f“out token level. out = !kpair.dfn (!kpair.π₁.dfn token)
    (!insert.dfn level (!kpair.π₂.dfn token))”

def lowerTokenDef : SetTheorySemisentence 3 :=
  f“out token level. out = !kpair.dfn (!kpair.π₁.dfn token)
    (!sdiff.dfn (!kpair.π₂.dfn token) (!singleton.dfn level))”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem raiseToken_defines : ℒₛₑₜ-function₂[V] (raiseToken : V → V → V) via raiseTokenDef :=
  .mk fun v => by
    simp [raiseTokenDef,kpair.defined.iff,kpair.π₁.defined.iff,kpair.π₂.defined.iff,
      insert.defined.iff,raiseToken,tokenVertex,tokenPath]

noncomputable def lowerToken (token level : V) : V :=
  ⟨tokenVertex token,tokenPath token \ ({level} : V)⟩ₖ

theorem lowerToken_defines : ℒₛₑₜ-function₂[V] (lowerToken : V → V → V) via lowerTokenDef :=
  .mk fun v => by
    simp [lowerTokenDef,kpair.defined.iff,kpair.π₁.defined.iff,kpair.π₂.defined.iff,
      sdiff.defined.iff,singleton.defined.iff,lowerToken,tokenVertex,tokenPath]

theorem lowerToken_defined : ℒₛₑₜ-function₂[V] (lowerToken : V → V → V) :=
  lowerToken_defines.to_definable

@[simp] theorem lowerToken_vertex (token level : V) :
    tokenVertex (lowerToken token level) = tokenVertex token := tokenVertex_pair ..

@[simp] theorem lowerToken_path (token level : V) :
    tokenPath (lowerToken token level) = tokenPath token \ ({level} : V) := tokenPath_pair ..

theorem lowerToken_raise {pool old level token : V} (formed : TokenAt pool old token)
    (above : old ∈ level) : lowerToken (raiseToken token level) level = token := by
  simp only [lowerToken,raiseToken_vertex,raiseToken_path,formed.path.raise_delete above]
  exact formed.1.symm

theorem raiseToken_lower {pool level token : V} (formed : TokenAt pool level token)
    (proper : level ≠ 0) : raiseToken (lowerToken token level) level = token := by
  have top := formed.path.type_member proper
  have paths : insert level (tokenPath token \ ({level} : V)) = tokenPath token := by
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_insert,mem_sdiff_iff,mem_singleton_iff]
    constructor
    · exact fun h => h.elim (fun same => same.symm ▸ top) And.left
    · intro h
      by_cases same : x = level
      · exact Or.inl same
      · exact Or.inr ⟨h,same⟩
  simp only [raiseToken,lowerToken_vertex,lowerToken_path,paths]
  exact formed.1.symm

theorem lowerToken_typed {pool old level source target : V}
    (source_typed : TokenAt pool old source) (target_typed : TokenAt pool level target)
    (above : old ∈ level) (paths : tokenPath target = insert level (tokenPath source))
    (atoms : Pool.IsAtom (tokenVertex source) → Pool.IsAtom (tokenVertex target)) :
    TokenAt pool old (lowerToken target level) := by
  have deleted : tokenPath target \ ({level} : V) = tokenPath source := by
    rw [paths,source_typed.path.raise_delete above]
  apply (tokenAt_iff_exists pool old _).mpr
  refine ⟨tokenVertex target,target_typed.vertex_in,tokenPath source,source_typed.path_in,
    ?_,source_typed.path,target_typed.sort,?_⟩
  · simp only [lowerToken,deleted]
  · intro raw
    exact atoms (raw ▸ source_typed |>.raw_atom)

theorem PathAt.minimum_raise {p old level : V} (path : PathAt p old) (proper : old ≠ 0)
    (ordinal : IsOrdinal level) (above : old ∈ level) :
    pathMinimum (insert level p) = pathMinimum p := by
  have populated : IsNonempty p := ⟨old,path.type_member proper⟩
  have oldMinimum := path.1.minimum_spec populated
  have raised := path.raise ordinal above
  have newMinimum := raised.1.minimum_spec ⟨level,mem_insert.mpr (.inl rfl)⟩
  apply SetTheory.subset_antisymm
  · exact newMinimum.2 _ (mem_insert.mpr (.inr oldMinimum.1))
  · rcases mem_insert.mp newMinimum.1 with top | old
    · rw [top]
      exact subset_trans (path.member_subset oldMinimum.1) (ordinal.transitive old above)
    · exact oldMinimum.2 _ old

theorem PathAt.tail_raise {p old level : V} (path : PathAt p old) (proper : old ≠ 0)
    (ordinal : IsOrdinal level) (above : old ∈ level) :
    pathTail (insert level p) = insert level (pathTail p) := by
  have topDifferent : level ≠ pathMinimum p := by
    intro same
    have oldMinimum := path.1.minimum_spec ⟨old,path.type_member proper⟩
    exact path.below_new above (same.symm ▸ oldMinimum.1)
  apply mem_ext_iff.mpr
  intro x
  simp only [mem_pathTail,path.minimum_raise proper ordinal above,mem_insert]
  constructor
  · rintro ⟨top | old,different⟩
    · exact Or.inl top
    · exact Or.inr ⟨old,different⟩
  · rintro (rfl | ⟨old,different⟩)
    · exact ⟨Or.inl rfl,topDifferent⟩
    · exact ⟨Or.inr old,different⟩

theorem PathAt.tail_minimum_raise {p old level : V} (path : PathAt p old) (proper : old ≠ 0)
    (ordinal : IsOrdinal level) (above : old ∈ level) (nonempty : IsNonempty (pathTail p)) :
    pathMinimum (pathTail (insert level p)) = pathMinimum (pathTail p) := by
  rw [path.tail_raise proper ordinal above]
  exact (path.tail nonempty).minimum_raise proper ordinal above

end OpenTuring.SetTheory.Supported
