module
public import OpenTuring.SetTheory.Supported.TokenTuples

/-! Descriptor eligibility from a represented lower-code family.  Raw
codes select an atom coordinate; proper codes carry a signature anchor. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def descriptorDef : SetTheorySemisentence 5 :=
  f“pool books level code tuple. !tokenTupleDef pool level tuple ∧
    ((!Pool.zeroDef level ∧ code = !kpair.dfn (!lh.dfn tuple) (!kpair.π₂.dfn code) ∧
      !kpair.π₂.dfn code ∈ !lh.dfn tuple) ∨
     (¬!Pool.zeroDef level ∧ code ∈ !value.dfn books level ∧
      !sameSignatureDef (!kpair.π₁.dfn code) tuple))”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Descriptor (pool books level code tuple : V) : Prop := TokenTuple pool level tuple ∧
  ((level = 0 ∧ code = (⟨lh tuple, kpair.π₂ code⟩ₖ : V) ∧ kpair.π₂ code ∈ lh tuple) ∨
    (level ≠ 0 ∧ code ∈ value books level ∧ SameSignature (kpair.π₁ code) tuple))

theorem descriptor_defines : Defined
    (fun v : Fin 5 → V => Descriptor (v 0) (v 1) (v 2) (v 3) (v 4)) descriptorDef :=
  .mk fun v => by
    simp [descriptorDef, tokenTuple_defines.iff, Pool.zeroDef_defines.iff, kpair.defined.iff,
      kpair.π₁.defined.iff, kpair.π₂.defined.iff, lh.defined.iff, value.defined.iff,
      sameSignature_defines.iff, Descriptor]

theorem descriptor_defined : Language.Definable ℒₛₑₜ
    (fun v : Fin 5 → V => Descriptor (v 0) (v 1) (v 2) (v 3) (v 4)) := descriptor_defines.to_definable

namespace Descriptor

theorem tuple {pool books level code tuple : V} (formed : Descriptor pool books level code tuple) :
    TokenTuple pool level tuple := formed.1

theorem replace_tuple {pool books level code first second : V}
    (formed : Descriptor pool books level code first) (typed : TokenTuple pool level second)
    (same : SameSignature first second) : Descriptor pool books level code second := by
  refine ⟨typed, ?_⟩
  rcases formed.2 with ⟨raw, shape, index⟩ | ⟨proper, member, signature⟩
  · exact .inl ⟨raw, same.1 ▸ shape, same.1 ▸ index⟩
  · exact .inr ⟨proper, member, signature.trans same⟩

theorem raw_atom {pool books code tuple i : V} (formed : Descriptor pool books 0 code tuple)
    (index : i ∈ lh tuple) : Pool.IsAtom (tokenVertex (znth tuple i)) :=
  (formed.tuple.entry index).raw_atom

theorem raw_code {pool books code tuple : V} (formed : Descriptor pool books 0 code tuple) :
    code = (⟨lh tuple, kpair.π₂ code⟩ₖ : V) ∧ kpair.π₂ code ∈ lh tuple := by
  rcases formed.2 with raw | proper
  · exact raw.2
  · exact (proper.1 rfl).elim

end Descriptor
end OpenTuring.SetTheory.Supported
