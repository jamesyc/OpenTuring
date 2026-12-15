module
public import OpenTuring.SetTheory.Supported.Descriptors
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! The actual represented domain of every lower decoder.  It contains
all eligible descriptor pairs, including every internal finite arity. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def descriptorPairDef : SetTheorySemisentence 4 :=
  f“pool books level pair. pair = !kpair.dfn (!kpair.π₁.dfn pair) (!kpair.π₂.dfn pair) ∧
    !descriptorDef pool books level (!kpair.π₁.dfn pair) (!kpair.π₂.dfn pair)”

def descriptorDomainDef : SetTheorySemisentence 4 :=
  f“out pool books level. ∀ pair, pair ∈ out ↔ !descriptorPairDef pool books level pair ∧
    !kpair.π₂.dfn pair ∈ pool ∧
    ((!kpair.π₁.dfn pair ∈ !prod.dfn (!isω) (!isω)) ∨ !kpair.π₁.dfn pair ∈ !value.dfn books level)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def DescriptorPair (pool books level pair : V) : Prop :=
  pair = (⟨kpair.π₁ pair, kpair.π₂ pair⟩ₖ : V) ∧
    Descriptor pool books level (kpair.π₁ pair) (kpair.π₂ pair)

theorem descriptorPair_defines : Defined
    (fun v : Fin 4 → V => DescriptorPair (v 0) (v 1) (v 2) (v 3)) descriptorPairDef :=
  .mk fun v => by
    simp [descriptorPairDef, kpair.defined.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      descriptor_defines.iff, Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq,
      Fin.forall_fin_succ, DescriptorPair]
    intro _shape
    constructor
    · intro typed
      exact typed _ _ _ _ _ rfl rfl rfl rfl rfl
    · intro typed
      rintro _ _ _ _ _ rfl rfl rfl rfl rfl
      exact typed

theorem descriptorPair_defined : ℒₛₑₜ-relation₄[V] (DescriptorPair : V → V → V → V → Prop) :=
  descriptorPair_defines.to_definable

noncomputable def descriptorDomain (pool books level : V) : V :=
  sep ((((ω : V) ×ˢ (ω : V)) ∪ value books level) ×ˢ pool) (DescriptorPair pool books level)
    (by
      let _ := descriptorPair_defined (V := V)
      exact Language.DefinableRel₄.comp (P := DescriptorPair)
        (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
        (Language.DefinableFunction.const level) (Language.DefinableFunction.projection 0))

theorem mem_descriptorDomain {pool books level pair : V} : pair ∈ descriptorDomain pool books level ↔
    pair ∈ (((ω : V) ×ˢ (ω : V)) ∪ value books level) ×ˢ pool ∧ DescriptorPair pool books level pair := mem_sep_iff

theorem mem_descriptorDomain_iff {pool books level pair : V} : pair ∈ descriptorDomain pool books level ↔
    DescriptorPair pool books level pair ∧ kpair.π₂ pair ∈ pool ∧
      (kpair.π₁ pair ∈ (ω : V) ×ˢ (ω : V) ∨ kpair.π₁ pair ∈ value books level) := by
  constructor
  · intro member
    obtain ⟨bound, valid⟩ := mem_descriptorDomain.mp member
    obtain ⟨code, codeIn, tuple, tupleIn, rfl⟩ := mem_prod_iff.mp bound
    exact ⟨valid, by simpa only [kpair.π₂_kpair] using tupleIn,
      by simpa only [kpair.π₁_kpair] using mem_union_iff.mp codeIn⟩
  · rintro ⟨valid, tupleIn, codeIn⟩
    exact mem_descriptorDomain.mpr ⟨mem_prod_iff.mpr
      ⟨kpair.π₁ pair, mem_union_iff.mpr codeIn, kpair.π₂ pair, tupleIn, valid.1⟩, valid⟩

theorem descriptorDomain_defines : ℒₛₑₜ-function₃[V] (descriptorDomain : V → V → V → V) via descriptorDomainDef :=
  .mk fun v => by
    simp [descriptorDomainDef, descriptorPair_defines.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      prod.defined.iff, ω.defined.iff, value.defined.iff,
      mem_ext_iff (y := descriptorDomain (v 1) (v 2) (v 3)), mem_descriptorDomain_iff]

theorem descriptorDomain_defined : ℒₛₑₜ-function₃[V] (descriptorDomain : V → V → V → V) :=
  descriptorDomain_defines.to_definable

theorem descriptorDomain_reads {order : DefinableGlobalWellOrder V} {pool books level code tuple : V}
    (closed : ClosedPool order pool) :
    (⟨code, tuple⟩ₖ : V) ∈ descriptorDomain pool books level ↔ Descriptor pool books level code tuple := by
  constructor
  · intro member
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_descriptorDomain.mp member).2.2
  · intro descriptor
    have codeIn : code ∈ ((ω : V) ×ˢ (ω : V)) ∪ value books level := by
      rcases descriptor.2 with raw | proper
      · apply mem_union_iff.mpr
        apply Or.inl
        rw [raw.2.1]
        exact mem_prod_iff.mpr ⟨lh tuple, descriptor.tuple.length_natural, kpair.π₂ code,
          IsTransitive.ω.transitive _ descriptor.tuple.length_natural _ raw.2.2, rfl⟩
      · exact mem_union_iff.mpr (.inr proper.2.1)
    exact mem_descriptorDomain.mpr ⟨mem_prod_iff.mpr
      ⟨code, codeIn, tuple, descriptor.tuple.in_closedPool closed, rfl⟩, by
        simp only [DescriptorPair, kpair.π₁_kpair, kpair.π₂_kpair]
        exact ⟨True.intro, descriptor⟩⟩

theorem descriptorDomain_pair {pool books level pair : V} (member : pair ∈ descriptorDomain pool books level) :
    DescriptorPair pool books level pair := (mem_descriptorDomain.mp member).2

end OpenTuring.SetTheory.Supported
