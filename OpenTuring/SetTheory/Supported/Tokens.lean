module
public import OpenTuring.SetTheory.Supported.Paths
public import OpenTuring.SetTheory.Supported.PoolCodes

/-! Internally represented path tokens and their raising operation.
The raw level permits atom tokens only. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def tokenVertex (token : V) : V := kpair.π₁ token
noncomputable def tokenPath (token : V) : V := kpair.π₂ token

def TokenAt (pool level token : V) : Prop :=
  token = (⟨tokenVertex token, tokenPath token⟩ₖ : V) ∧
    tokenVertex token ∈ pool ∧ tokenPath token ∈ pool ∧ PathAt (tokenPath token) level ∧
    (Pool.IsAtom (tokenVertex token) ∨ Pool.IsLabel (tokenVertex token)) ∧
    (level = 0 → Pool.IsAtom (tokenVertex token))

theorem tokenAt_defined : ℒₛₑₜ-relation₃[V] (TokenAt : V → V → V → Prop) := by
  let pathDef := pathAt_defined (V := V)
  let atomDef := Pool.isAtom_defined (V := V)
  let labelDef := Pool.isLabel_defined (V := V)
  unfold TokenAt tokenVertex tokenPath
  definability

@[simp] theorem tokenVertex_pair (vertex path : V) : tokenVertex (⟨vertex, path⟩ₖ : V) = vertex :=
  kpair.π₁_kpair vertex path

@[simp] theorem tokenPath_pair (vertex path : V) : tokenPath (⟨vertex, path⟩ₖ : V) = path :=
  kpair.π₂_kpair vertex path

theorem tokenAt_iff_exists (pool level token : V) : TokenAt pool level token ↔
    ∃ vertex ∈ pool, ∃ path ∈ pool, token = (⟨vertex, path⟩ₖ : V) ∧ PathAt path level ∧
      (Pool.IsAtom vertex ∨ Pool.IsLabel vertex) ∧ (level = 0 → Pool.IsAtom vertex) := by
  constructor
  · intro h
    exact ⟨_, h.2.1, _, h.2.2.1, h.1, h.2.2.2⟩
  · rintro ⟨vertex, vertexIn, path, pathIn, rfl, formed, sort, raw⟩
    simpa only [TokenAt, tokenVertex_pair, tokenPath_pair, true_and] using
      ⟨vertexIn, pathIn, formed, sort, raw⟩

noncomputable def tokens (pool level : V) : V :=
  sep (pool ×ˢ pool) (TokenAt pool level) (by let tokenDef := tokenAt_defined (V := V); definability)

theorem mem_tokens (pool level token : V) : token ∈ tokens pool level ↔ TokenAt pool level token := by
  rw [tokens, mem_sep_iff]
  constructor
  · exact And.right
  · intro h
    exact ⟨mem_prod_iff.mpr ⟨_, h.2.1, _, h.2.2.1, h.1⟩, h⟩

theorem tokens_defined : ℒₛₑₜ-function₂[V] (tokens : V → V → V) := by
  let tokenDef := tokenAt_defined (V := V)
  let R (out pool level : V) := ∀ token, token ∈ out ↔ TokenAt pool level token
  have defined : ℒₛₑₜ-relation₃[V] R := by unfold R; definability
  exact defined.of_iff fun v => by
    change v 0 = tokens (v 1) (v 2) ↔ R (v 0) (v 1) (v 2)
    unfold R
    rw [mem_ext_iff]
    constructor
    · exact fun reads token => (reads token).trans (mem_tokens (v 1) (v 2) token)
    · exact fun reads token => (reads token).trans (mem_tokens (v 1) (v 2) token).symm

namespace TokenAt

theorem path {pool level token : V} (formed : TokenAt pool level token) : PathAt (tokenPath token) level :=
  formed.2.2.2.1

theorem vertex_in {pool level token : V} (formed : TokenAt pool level token) : tokenVertex token ∈ pool :=
  formed.2.1

theorem path_in {pool level token : V} (formed : TokenAt pool level token) : tokenPath token ∈ pool :=
  formed.2.2.1

theorem sort {pool level token : V} (formed : TokenAt pool level token) :
    Pool.IsAtom (tokenVertex token) ∨ Pool.IsLabel (tokenVertex token) := formed.2.2.2.2.1

theorem raw_atom {pool token : V} (formed : TokenAt pool 0 token) : Pool.IsAtom (tokenVertex token) :=
  formed.2.2.2.2.2 rfl

theorem raw_path {pool token : V} (formed : TokenAt pool 0 token) : tokenPath token = ∅ :=
  formed.path.1.type_zero_iff.mp formed.path.2

theorem label_proper {pool level token : V} (formed : TokenAt pool level token)
    (label : Pool.IsLabel (tokenVertex token)) : level ≠ 0 :=
  fun zero => Pool.atom_not_label (formed.2.2.2.2.2 zero) label

theorem in_closedPool {order : DefinableGlobalWellOrder V} {pool level token : V}
    (closed : ClosedPool order pool) (formed : TokenAt pool level token) : token ∈ pool :=
  formed.1.symm ▸ closed.orderedPair formed.vertex_in formed.path_in

theorem code {order : DefinableGlobalWellOrder V} {pool level vertex path : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (inside : vertex ∈ pool)
    (pathAt : PathAt path level) (sort : Pool.IsAtom vertex ∨ Pool.IsLabel vertex)
    (raw : level = 0 → Pool.IsAtom vertex) : TokenAt pool level (⟨vertex, path⟩ₖ : V) :=
  (tokenAt_iff_exists pool level _).mpr ⟨vertex, inside, path, pathAt.in_closedPool closed index,
    rfl, pathAt, sort, raw⟩

end TokenAt

noncomputable def raiseToken (token level : V) : V := ⟨tokenVertex token, insert level (tokenPath token)⟩ₖ

theorem raiseToken_defined : ℒₛₑₜ-function₂[V] (raiseToken : V → V → V) := by
  unfold raiseToken tokenVertex tokenPath
  definability

@[simp] theorem raiseToken_vertex (token level : V) : tokenVertex (raiseToken token level) = tokenVertex token :=
  tokenVertex_pair ..

@[simp] theorem raiseToken_path (token level : V) : tokenPath (raiseToken token level) = insert level (tokenPath token) :=
  tokenPath_pair ..

theorem raiseToken_typed {order : DefinableGlobalWellOrder V} {pool old level token : V}
    (closed : ClosedPool order pool) (formed : TokenAt pool old token)
    (ordinal : IsOrdinal level) (above : old ∈ level) (index : level ∈ pool) :
    TokenAt pool level (raiseToken token level) := by
  apply TokenAt.code closed index formed.vertex_in (formed.path.raise ordinal above) formed.sort
  intro zero
  exact (not_mem_empty (by simpa only [zero, zero_def] using above)).elim

theorem raiseToken_injective {pool old level first second : V}
    (one : TokenAt pool old first) (two : TokenAt pool old second) (above : old ∈ level)
    (same : raiseToken first level = raiseToken second level) : first = second := by
  obtain ⟨vertices, raisedPaths⟩ := kpair_inj same
  have paths := one.path.raise_injective two.path above raisedPaths
  exact one.1.trans ((congrArg₂ kpair vertices paths).trans two.1.symm)

def TokenIncidence (first second : V) : Prop := tokenPath first = tokenPath second ∧
  Pool.IsAtom (tokenVertex first) ∧ Pool.IsLabel (tokenVertex second) ∧
    Pool.Incidence (tokenVertex first) (tokenVertex second)

theorem tokenIncidence_defined : ℒₛₑₜ-relation[V] (TokenIncidence : V → V → Prop) := by
  let atomDef := Pool.isAtom_defined (V := V)
  let labelDef := Pool.isLabel_defined (V := V)
  let incidenceDef := Pool.incidence_defined (V := V)
  unfold TokenIncidence tokenVertex tokenPath
  definability

theorem raiseToken_incidence {pool old level first second : V}
    (one : TokenAt pool old first) (two : TokenAt pool old second) (above : old ∈ level) :
    TokenIncidence (raiseToken first level) (raiseToken second level) ↔ TokenIncidence first second := by
  simp only [TokenIncidence, raiseToken_vertex, raiseToken_path]
  have paths : insert level (tokenPath first) = insert level (tokenPath second) ↔ tokenPath first = tokenPath second :=
    ⟨one.path.raise_injective two.path above, fun same => congrArg (Insert.insert level) same⟩
  rw [paths]

end OpenTuring.SetTheory.Supported
