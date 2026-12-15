module
public import OpenTuring.SetTheory.Omega.Parity

/-! The internally recursive parity bit agrees with the arithmetic
characterization by a double or the successor of a double. -/
@[expose] public section
namespace OpenTuring.OmegaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem double_succ {count : V} (finite : count ∈ (ω : V)) :
    add (succ count) (succ count) = succ (succ (add count count)) := by
  rw [add_succ _ _ finite,succ_add _ _ finite]

theorem parity_double {count : V} (finite : count ∈ (ω : V)) :
    parity (add count count) = 0 := by
  refine naturalNumber_induction (fun count => parity (add count count) = 0)
    (by definability) (by simp only [add_zero,parity_zero]) ?_ count finite
  intro previous natural prior
  rw [double_succ natural,parity_succ_succ (add_mem_omega _ _ natural natural)]
  exact prior

theorem parity_double_succ {count : V} (finite : count ∈ (ω : V)) :
    parity (succ (add count count)) = 1 :=
  (parity_succ_one_iff (add_mem_omega _ _ finite finite)).mpr (parity_double finite)

theorem parity_representation {count : V} (finite : count ∈ (ω : V)) :
    ∃ half ∈ (ω : V),
      (count = add half half ∧ parity count = 0) ∨
      (count = succ (add half half) ∧ parity count = 1) := by
  refine naturalNumber_induction (fun count => ∃ half ∈ (ω : V),
      (count = add half half ∧ parity count = 0) ∨
      (count = succ (add half half) ∧ parity count = 1)) (by definability) ?_ ?_ count finite
  · exact ⟨0,zero_mem_ω,Or.inl ⟨(add_zero _).symm,parity_zero⟩⟩
  · intro previous natural prior
    obtain ⟨half,halfNat,⟨same,even⟩ | ⟨same,odd⟩⟩ := prior
    · exact ⟨half,halfNat,Or.inr ⟨congrArg succ same,(parity_succ_one_iff natural).mpr even⟩⟩
    · exact ⟨succ half,ω_succ_closed halfNat,Or.inl
        ⟨(congrArg succ same).trans (double_succ halfNat).symm,(parity_succ_zero_iff natural).mpr odd⟩⟩

theorem parity_zero_iff_double {count : V} (finite : count ∈ (ω : V)) :
    parity count = 0 ↔ ∃ half ∈ (ω : V), count = add half half := by
  constructor
  · intro even
    obtain ⟨half,natural,⟨same,_⟩ | ⟨_,odd⟩⟩ := parity_representation finite
    · exact ⟨half,natural,same⟩
    · exact (SetTheory.zero_ne_one (even.symm.trans odd)).elim
  · rintro ⟨half,natural,rfl⟩
    exact parity_double natural

theorem parity_one_iff_successor_double {count : V} (finite : count ∈ (ω : V)) :
    parity count = 1 ↔ ∃ half ∈ (ω : V), count = succ (add half half) := by
  constructor
  · intro odd
    obtain ⟨half,natural,⟨_,even⟩ | ⟨same,_⟩⟩ := parity_representation finite
    · exact (SetTheory.zero_ne_one (even.symm.trans odd)).elim
    · exact ⟨half,natural,same⟩
  · rintro ⟨half,natural,rfl⟩
    exact parity_double_succ natural

end OpenTuring.OmegaInterpretation
