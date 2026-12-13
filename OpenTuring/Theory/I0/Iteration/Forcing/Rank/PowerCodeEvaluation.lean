module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularLimit
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.PowerCodes

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem preimage_code {C A m D : V} (fn : m ∈ A ^ C) (onto : range m = A) (small : D ⊆ A) :
    ∃ c ⊆ C, range (m ↾ c) = D := by
  let sel (a : V) := value m a ∈ D
  have ds : ℒₛₑₜ-predicate[V] sel := by unfold sel; definability
  let c := sep C sel ds
  letI := IsFunction.of_mem fn
  refine ⟨c,fun _ hx => (mem_sep_iff.mp hx).1,mem_ext_iff.mpr (fun y => ?_)⟩
  rw [mem_range_iff]
  constructor
  · rintro ⟨a,edge⟩
    obtain ⟨hit,ha⟩ := kpair_mem_restrict_iff.mp edge
    exact value_of_entry hit ▸ (show value m a ∈ D from (mem_sep_iff.mp ha).2)
  · intro dy
    obtain ⟨a,hit⟩ := mem_range_iff.mp (onto.symm ▸ small y dy)
    exact ⟨a,kpair_mem_restrict_iff.mpr ⟨hit,mem_sep_iff.mpr ⟨(mem_of_mem_functions fn hit).1,(congrArg (fun b : V => b ∈ D) (value_of_entry hit)).mpr dy⟩⟩⟩

@[expose] noncomputable def powerCodeValue (X eval filter pairs code : V) : V :=
  weightedImage X eval filter (range (pairs ↾ code))

def powerCodeValueDef : SetTheorySemisentence 6 :=
  “z X E G q s. ∃ t r, !restrict.dfn t q s ∧ !range.dfn r t ∧ !weightedImageDef z X E G r”

theorem powerCodeValue_defines : DefinedFunction (fun v : Fin 5 → V =>
    powerCodeValue (v 0) (v 1) (v 2) (v 3) (v 4)) powerCodeValueDef :=
  .mk fun v => by simp [powerCodeValueDef,powerCodeValue,weightedImage_defines.iff,restrict.defined.iff,range.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- With indices and conditions in the old carrier, every set of
presented values has a code in the old power set of that carrier.
Evaluation is first-order, including its filter and pairing parameters. -/
theorem powerCodeValue_covers [Countable V] {P o one T C m : V} (law : Iteration.OrderLaws P o one)
    (H : GroundGeneric P (Refines o)) (ps : P ⊆ C) (ts : T ⊆ C) (pair : m ∈ (C ×ˢ C) ^ C) (onto : range m = C ×ˢ C)
    (G X E : GenericExtension law.2.1 H law.1) (filter : ∀ u, u ∈ G ↔ ∃ p, H.holds p ∧ u = check law.2.1 H law.1 one p)
    (fn : letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
      E ∈ X ^ (check law.2.1 H law.1 one T))
    (full : letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2; range E = X) :
    letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
    let f := check law.2.1 H law.1 one
    ∀ z ∈ ℘ X, ∃ s ∈ ℘ C, powerCodeValue X E G (f m) (f s) = z := by
  letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
  let j := checkEmbedding law.2.1 H law.1 law.2.2.1 law.2.2.2
  let f := j.toEmbedding
  dsimp only
  intro z hz
  obtain ⟨D,small,eq⟩ := weightedImage_covers law H T G X E filter fn full z (mem_power_iff.mp hz)
  have inBox : D ⊆ C ×ˢ C := by
    intro t ht
    obtain ⟨a,ha,p,hp,rfl⟩ := mem_prod_iff.mp (small t ht)
    exact mem_prod_iff.mpr ⟨a,ts a ha,p,ps p hp,rfl⟩
  obtain ⟨s,sub,decode⟩ := preimage_code pair onto inBox
  have rf := ClosedChoice.restriction_fn pair sub
  have named : m ↾ s ∈ D ^ s := decode ▸ mem_function_range_of_mem_function rf
  have encoded := j.map_onto named decode
  rw [j.map_restriction pair s] at encoded
  exact ⟨s,mem_power_iff.mpr sub,(congrArg (weightedImage X E G) encoded).trans eq.symm⟩

end OpenTuring.SetTheory.Forcing
