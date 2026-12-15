module
public import OpenTuring.SetTheory.Supported.Names

/-! The represented argument domain of a proper-stage decoder is defined
directly from its newly constructed name set. It agrees with the ordinary
descriptor domain once that name set is stored in the stage history. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

def nameDomainDef : SetTheorySemisentence 4 :=
  f“out pool height codes. ∀ pair, pair ∈ out ↔ pair ∈ !prod.dfn codes pool ∧
    !tokenTupleDef pool height (!kpair.π₂.dfn pair) ∧
    !sameSignatureDef (!kpair.π₁.dfn (!kpair.π₁.dfn pair)) (!kpair.π₂.dfn pair)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def nameDomain (pool height codes : V) : V :=
  sep (codes ×ˢ pool) (fun pair => TokenTuple pool height (kpair.π₂ pair) ∧
    SameSignature (kpair.π₁ (kpair.π₁ pair)) (kpair.π₂ pair)) (by
      let _ := tokenTuple_defined (V := V)
      let _ := sameSignature_defined (V := V)
      definability)

theorem mem_nameDomain {pool height codes pair : V} : pair ∈ nameDomain pool height codes ↔
    pair ∈ codes ×ˢ pool ∧ TokenTuple pool height (kpair.π₂ pair) ∧
      SameSignature (kpair.π₁ (kpair.π₁ pair)) (kpair.π₂ pair) := mem_sep_iff

theorem nameDomain_defines : ℒₛₑₜ-function₃[V] (nameDomain : V → V → V → V) via nameDomainDef :=
  .mk fun v => by
    change nameDomainDef.Evalb v ↔ v 0 = nameDomain (v 1) (v 2) (v 3)
    rw [mem_ext_iff]
    simp [nameDomainDef, prod.defined.iff, tokenTuple_defines.iff,
      kpair.π₁.defined.iff, kpair.π₂.defined.iff, sameSignature_defines.iff, mem_nameDomain]

theorem nameDomain_pair {pool height codes pair : V} (member : pair ∈ nameDomain pool height codes) :
    pair = (⟨kpair.π₁ pair, kpair.π₂ pair⟩ₖ : V) ∧ kpair.π₁ pair ∈ codes ∧
      TokenTuple pool height (kpair.π₂ pair) ∧ SameSignature (kpair.π₁ (kpair.π₁ pair)) (kpair.π₂ pair) := by
  obtain ⟨bound, typed, signature⟩ := mem_nameDomain.mp member
  obtain ⟨code, codeIn, tuple, _, rfl⟩ := mem_prod_iff.mp bound
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at typed signature ⊢
  exact ⟨True.intro, codeIn, typed, signature⟩

theorem nameDomain_reads {order : DefinableGlobalWellOrder V} {pool height codes code tuple : V}
    (closed : ClosedPool order pool) :
    (⟨code, tuple⟩ₖ : V) ∈ nameDomain pool height codes ↔
      code ∈ codes ∧ TokenTuple pool height tuple ∧ SameSignature (kpair.π₁ code) tuple := by
  constructor
  · intro member
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (nameDomain_pair member).2
  · rintro ⟨codeIn, typed, signature⟩
    exact mem_nameDomain.mpr ⟨mem_prod_iff.mpr ⟨code, codeIn, tuple, typed.in_closedPool closed, rfl⟩,
      by simpa only [kpair.π₂_kpair] using typed,
      by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using signature⟩

theorem nameDomain_eq_descriptorDomain {order : DefinableGlobalWellOrder V} {pool books height codes : V}
    (closed : ClosedPool order pool) (proper : height ≠ 0) (stored : value books height = codes) :
    nameDomain pool height codes = descriptorDomain pool books height := by
  apply mem_ext_iff.mpr
  intro pair
  constructor
  · intro member
    obtain ⟨shape, codeIn, typed, signature⟩ := nameDomain_pair member
    rw [shape]
    exact (descriptorDomain_reads closed).mpr ⟨typed, Or.inr ⟨proper, stored.symm ▸ codeIn, signature⟩⟩
  · intro member
    obtain ⟨shape, typed, raw | valid⟩ := descriptorDomain_pair member
    · exact (proper raw.1).elim
    · rw [shape]
      exact (nameDomain_reads closed).mpr ⟨stored ▸ valid.2.1, typed, valid.2.2⟩

end OpenTuring.SetTheory.Supported
