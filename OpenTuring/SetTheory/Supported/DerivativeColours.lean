module
public import OpenTuring.SetTheory.Supported.DerivativePaths
public import OpenTuring.SetTheory.Supported.ParentCoordinates

/-! Existing colours and their coordinates commute with adjoining a new top
level. A singleton old path may acquire a colour; reflection is therefore
stated only for paths whose old tail is nonempty. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem colourSource_raise (token level : V) :
    colourSource (raiseToken token level) = colourSource token := by
  simp only [colourSource,raiseToken_vertex]

@[simp] theorem colourCode_raise (token level : V) :
    colourCode (raiseToken token level) = colourCode token := by
  simp only [colourCode,raiseToken_vertex]

@[simp] theorem colourArguments_raise (token level : V) :
    colourArguments (raiseToken token level) = colourArguments token := by
  simp only [colourArguments,raiseToken_vertex]

theorem Coloured.raise {order : DefinableGlobalWellOrder V} {pool books old level token : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) (coloured : Coloured pool books old token) :
    Coloured pool books level (raiseToken token level) := by
  obtain ⟨data,nonempty,different,below,descriptor⟩ := coloured.parameters
  have minimum := coloured.1.path.minimum_raise coloured.proper ordinal above
  have tail := coloured.1.path.tail_raise coloured.proper ordinal above
  have nextMinimum := coloured.1.path.tail_minimum_raise coloured.proper ordinal above nonempty
  refine ⟨raiseToken_typed closed coloured.1 ordinal above index,?_,
    colourSource token,pathMinimum (tokenPath token),colourCode token,colourArguments token,
    insert level (pathTail (tokenPath token)),?_,?_,different,?_,descriptor⟩
  · simpa only [raiseToken_vertex] using coloured.2.1
  · refine ⟨?_,?_,?_,?_⟩
    · simpa only [raiseToken_path] using minimum.symm
    · simpa only [raiseToken_path] using tail.symm
    · simpa only [raiseToken_vertex] using data.2.2.1
    · simpa only [raiseToken_vertex] using data.2.2.2
  · exact ⟨level,mem_insert.mpr (.inl rfl)⟩
  · rw [← tail,nextMinimum]
    exact below

theorem Coloured.of_raise {pool books old level token : V}
    (typed : TokenAt pool old token) (proper : old ≠ 0) (ordinal : IsOrdinal level)
    (above : old ∈ level) (nonempty : IsNonempty (pathTail (tokenPath token)))
    (coloured : Coloured pool books level (raiseToken token level)) :
    Coloured pool books old token := by
  obtain ⟨data,_,different,below,descriptor⟩ := coloured.parameters
  have minimum := typed.path.minimum_raise proper ordinal above
  have tailMinimum := typed.path.tail_minimum_raise proper ordinal above nonempty
  refine ⟨typed,?_,colourSource token,pathMinimum (tokenPath token),colourCode token,
    colourArguments token,pathTail (tokenPath token),?_,nonempty,?_,?_,?_⟩
  · simpa only [raiseToken_vertex] using coloured.2.1
  · refine ⟨rfl,rfl,?_,?_⟩
    · simpa only [raiseToken_vertex,raiseToken_path,colourSource_raise,minimum] using data.2.2.1
    · simpa only [raiseToken_vertex,colourCode_raise,colourArguments_raise] using data.2.2.2
  · simpa only [colourSource_raise,raiseToken_path,minimum] using different
  · simpa only [colourSource_raise,raiseToken_path,tailMinimum] using below
  · simpa only [colourSource_raise,colourCode_raise,colourArguments_raise] using descriptor

theorem mergeToken_insert (tail token level : V) :
    mergeToken (insert level tail) token = raiseToken (mergeToken tail token) level := by
  simp only [raiseToken,mergeToken,tokenVertex_pair,tokenPath_pair]
  apply congrArg (kpair (tokenVertex token))
  apply mem_ext_iff.mpr
  intro x
  simp only [mem_union_iff,mem_insert]
  constructor
  · rintro (one | top | two)
    · exact Or.inr (Or.inl one)
    · exact Or.inl top
    · exact Or.inr (Or.inr two)
  · rintro (top | one | two)
    · exact Or.inr (Or.inl top)
    · exact Or.inl one
    · exact Or.inr (Or.inr two)

theorem Coloured.coordinates_raise {order : DefinableGlobalWellOrder V}
    {pool books old level token : V} (closed : ClosedPool order pool)
    (oldIndex : old ∈ pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) (coloured : Coloured pool books old token) :
    lh (parentCoordinates pool (raiseToken token level)) = lh (parentCoordinates pool token) ∧
      ∀ i ∈ lh (parentCoordinates pool token),
        znth (parentCoordinates pool (raiseToken token level)) i =
          raiseToken (znth (parentCoordinates pool token) i) level := by
  obtain ⟨_,nonempty,_,below,descriptor⟩ := coloured.parameters
  have raised := coloured.raise closed index ordinal above
  have raisedParameters := raised.parameters
  have low := coordinateTuple_spec closed oldIndex descriptor.tuple coloured.1.path nonempty below
  have high := coordinateTuple_spec closed index raisedParameters.2.2.2.2.tuple raised.1.path
    raisedParameters.2.1 raisedParameters.2.2.2.1
  simp only [colourSource_raise,colourArguments_raise] at high
  have coordinateEq : parentCoordinates pool (raiseToken token level) =
      coordinateTuple pool (colourSource token) (pathTail (tokenPath (raiseToken token level)))
        (colourArguments token) := by
    simp only [parentCoordinates,colourSource_raise,colourArguments_raise]
  rw [← coordinateEq] at high
  change TokenTuple pool old (parentCoordinates pool token) ∧
    lh (parentCoordinates pool token) = lh (colourArguments token) ∧
    (∀ i ∈ lh (colourArguments token), znth (parentCoordinates pool token) i =
      mergeToken (pathTail (tokenPath token)) (znth (colourArguments token) i)) at low
  change TokenTuple pool level (parentCoordinates pool (raiseToken token level)) ∧
    lh (parentCoordinates pool (raiseToken token level)) = lh (colourArguments token) ∧
    (∀ i ∈ lh (colourArguments token), znth (parentCoordinates pool (raiseToken token level)) i =
      mergeToken (pathTail (tokenPath (raiseToken token level)))
        (znth (colourArguments token) i)) at high
  refine ⟨high.2.1.trans low.2.1.symm,?_⟩
  intro i member
  have inArgs := low.2.1 ▸ member
  rw [high.2.2 i inArgs,low.2.2 i inArgs,raiseToken_path,
    coloured.1.path.tail_raise coloured.proper ordinal above,mergeToken_insert]

end OpenTuring.SetTheory.Supported
