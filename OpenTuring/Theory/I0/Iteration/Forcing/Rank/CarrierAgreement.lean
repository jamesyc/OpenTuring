module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.GenericSubsetAgreement

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (product_surjection)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.MembershipEndEmbedding
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs InverseReflection OpenTuring.SetTheory.OrdinalChoice
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (e : MembershipEndEmbedding V W)
local notation "f" => e.toEmbedding

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Bounded membership formulas are absolute along an end embedding. -/
theorem bounded_formula_iff {n : Nat} {φ : SetTheorySemisentence n} (bounded : ℬ[∈, ℒₛₑₜ].Closure φ)
    (v : Fin n → V) : φ.Evalb v ↔ φ.Evalb (f ∘ v) := by
  let inc : V ↪ₛ[ℒₛₑₜ] W :=
    { toFun := f
      func' := fun sym _ => nomatch sym
      rel' := by intro _ r args h; cases r with
                  | eq => exact congrArg f h
                  | mem => exact (e.mem_iff _ _).mpr h
      rel_inv' := by intro _ r args h; cases r with
                      | eq => exact e.toEmbedding.injective h
                      | mem => exact (e.mem_iff _ _).mp h
      toFun_inj := e.toEmbedding.injective }
  letI : (ℬ[∈, ℒₛₑₜ]).IsInitial inc :=
    { operator_iff := by
        intro R h x y
        change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator ℒₛₑₜ 2)) at h
        have eq := Set.mem_singleton_iff.mp h
        subst R
        simp only [Tarski.Structure.Mem.mem]
        exact (e.mem_iff x y).symm
      initial := by
        intro R h x y inside
        change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator ℒₛₑₜ 2)) at h
        have eq := Set.mem_singleton_iff.mp h
        subst R
        obtain ⟨z,_,hz⟩ := (e.mem_image_iff y x).mp ((Tarski.Structure.Mem.mem (L := ℒₛₑₜ) y (inc x)).mp inside)
        exact ⟨z,hz.symm⟩ }
  have eq : inc ∘ v = f ∘ v := rfl
  simpa only [Semiformula.Evalb.eq_1,Empty.eq_elim,eq] using Bounding.bounded_absolute inc bounded v Empty.elim

/-- A high-rank rule in the larger model can be recoded as a bounded
table. Agreement on subsets of the carrier and a pairing chart recovers
this table in the smaller model, where its branch already exists. -/
theorem carrier_history_choice_of_agreement (h γ : Ordinal V) (h' γ' : Ordinal W)
    (len : f γ.val = γ'.val) (closed : OpenTuring.SetTheory.Rank.SuccClosed h) (closed' : OpenTuring.SetTheory.Rank.SuccClosed h')
    (fits : γ.val ⊆ cumulativeLevel h.val) (rank : f (cumulativeLevel h.val) = cumulativeLevel h'.val)
    (carrier : f (℘ (cumulativeLevel h.val)) = ℘ (cumulativeLevel h'.val))
    (agree : ∀ z ⊆ f (℘ (cumulativeLevel h.val)), ∃ a : V, f a = z)
    {q : V} (sq : q ∈ ((℘ (cumulativeLevel h.val)) ×ˢ (℘ (cumulativeLevel h.val))) ^ (℘ (cumulativeLevel h.val)))
    (onto : range q = (℘ (cumulativeLevel h.val)) ×ˢ (℘ (cumulativeLevel h.val)))
    (dc : HistoryChoiceOn γ.val (℘ (cumulativeLevel h.val))) : HistoryChoiceOn γ'.val (℘ (cumulativeLevel h'.val)) := by
  let T := cumulativeLevel h.val
  let C := ℘ T
  obtain ⟨v,pair,surj⟩ := product_surjection sq onto C
  have cube := e.subset_agreement_image pair surj (e.subset_agreement_image sq onto agree)
  have fits' : γ'.val ⊆ cumulativeLevel h'.val := by rw [← rank,← len]; exact e.map_subset fits
  apply (history_choice_iff_bounded_tables h' γ' closed' fits').mpr
  intro r rule
  have short : γ.val ⊆ C := fun x hx => mem_power_iff.mpr ((OpenTuring.SetTheory.Rank.level_transitive h).transitive _ (fits x hx))
  have window := (e.map_product (γ.val ×ˢ C) C).trans (congrArg (fun u => u ×ˢ f C) (e.map_product γ.val C))
  have small : r ⊆ f ((γ.val ×ˢ C) ×ˢ C) := by rwa [window,len,show f C = _ from carrier]
  have lift : (γ.val ×ˢ C) ×ˢ C ⊆ (C ×ˢ C) ×ˢ C := by
    intro z hz
    obtain ⟨p,hp,c,hc,rfl⟩ := mem_prod_iff.mp hz
    obtain ⟨t,ht,b,hb,rfl⟩ := mem_prod_iff.mp hp
    exact mem_prod_iff.mpr ⟨_,mem_prod_iff.mpr ⟨t,short t ht,b,hb,rfl⟩,c,hc,rfl⟩
  obtain ⟨s,eq⟩ := cube r (subset_trans small (e.map_subset lift))
  have bound : s ⊆ (γ.val ×ˢ C) ×ˢ C := fun x hx => (e.mem_iff _ _).mp (small (f x) (eq ▸ (e.mem_iff _ _).mpr hx))
  let args : Fin 4 → V := ![T,C,γ.val,s]
  have old := (solvesTable_defines.iff args).mpr ((history_choice_iff_bounded_tables h γ closed fits).mp dc s bound)
  have new : SolvesTable (f T) (f C) (f γ.val) (f s) :=
    (solvesTable_defines.iff (f ∘ args)).mp ((e.bounded_formula_iff solvesTable_bounded args).mp old)
  simpa only [show f T = _ from rank,show f C = _ from carrier,len,eq] using new

end OpenTuring.SetTheory.MembershipEndEmbedding
