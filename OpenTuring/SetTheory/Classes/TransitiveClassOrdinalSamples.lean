module
public import OpenTuring.SetTheory.Order.OrdinalSampleEnumeration
public import OpenTuring.SetTheory.Classes.TransitiveClassGraphs
public import OpenTuring.SetTheory.Classes.EndEmbeddingWords

/-! Increasing ordinal-sample enumerations are absolute between a
transitive inner ZF model and its ambient model. Both directions retain
the actual represented sequence graph and its internal ordinal length. -/
@[expose] public section
namespace OpenTuring.SetTheory.Classes.TransitiveClass
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P

theorem ordinalSample_val {length sample sequence : Point}
    (enumeration : OrdinalSample.Enumerates length sample sequence) :
    OrdinalSample.Enumerates length.val sample.val sequence.val := by
  have sequenceNative : Seq sequence.val := inclusion.map_seq sequence enumeration.seq
  have lengthNative : lh sequence.val = length.val :=
    (inclusion.map_length sequence enumeration.seq).symm.trans (congrArg Subtype.val enumeration.length_eq)
  refine ⟨sequenceNative,lengthNative,(range_val sequence).symm.trans (congrArg Subtype.val enumeration.range_eq),?_,?_⟩
  · intro object member
    let point : Point := ⟨object,TransitiveClass.mem sample.property member⟩
    exact (ordinal_iff point).mp (enumeration.ordinals point member)
  · intro i iIn j jIn
    let first : Point := ⟨i,TransitiveClass.mem length.property iIn⟩
    let second : Point := ⟨j,TransitiveClass.mem length.property jIn⟩
    have firstValue : (znth sequence first).val = znth sequence.val i := inclusion.map_znth enumeration.seq first
    have secondValue : (znth sequence second).val = znth sequence.val j := inclusion.map_znth enumeration.seq second
    rw [←firstValue,←secondValue]
    exact enumeration.increasing first iIn second jIn

theorem ordinalSample_of_val {length sample sequence : Point}
    (enumeration : OrdinalSample.Enumerates length.val sample.val sequence.val) :
    OrdinalSample.Enumerates length sample sequence := by
  have domainNative : domain sequence.val = length.val :=
    enumeration.seq.lh_eq_domain_of.symm.trans enumeration.length_eq
  have functionNative : sequence.val ∈ sample.val ^ length.val := by
    simpa only [domainNative,enumeration.range_eq] using isFunction_iff.mp enumeration.seq.1
  have function : sequence ∈ sample ^ length := (function_iff sequence length sample).mpr functionNative
  have lengthOrdinal : IsOrdinal length := (ordinal_iff length).mpr
    (enumeration.length_eq ▸ isOrdinal_lh sequence.val)
  have seq : Seq sequence := ⟨IsFunction.of_mem function,length,domain_eq_of_mem_function function,lengthOrdinal⟩
  refine ⟨seq,seq.lh_eq_of (domain_eq_of_mem_function function),?_,?_,?_⟩
  · apply Subtype.val_injective
    exact (range_val sequence).trans enumeration.range_eq
  · intro object member
    exact (ordinal_iff object).mpr (enumeration.ordinals object.val member)
  · intro i iIn j jIn
    have firstValue : (znth sequence i).val = znth sequence.val i.val := inclusion.map_znth seq i
    have secondValue : (znth sequence j).val = znth sequence.val j.val := inclusion.map_znth seq j
    change i.val ∈ j.val ↔ (znth sequence i).val ∈ (znth sequence j).val
    rw [firstValue,secondValue]
    exact enumeration.increasing i.val iIn j.val jIn

theorem ordinalSample_iff (length sample sequence : Point) :
    OrdinalSample.Enumerates length sample sequence ↔ OrdinalSample.Enumerates length.val sample.val sequence.val :=
  ⟨ordinalSample_val,ordinalSample_of_val⟩

end OpenTuring.SetTheory.Classes.TransitiveClass
