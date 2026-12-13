module
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Store
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.Z.Z
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.SetTheory.Graphs.DefinableGraphs
public import OpenTuring.SetTheory.Rank.SuccessorClosure
public import OpenTuring.SetTheory.Graphs.FunctionFamilies
public import Init.Core
public import Init.Prelude
public import OpenTuring.SetTheory.Rank.FoundationSemantics

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A domain of size below γ is enumerated by an ordinal below γ.
This definition uses the ground model's ordinals, also in the absence of AC. -/
@[expose] def SmallDomain (γ D : V) : Prop := ∃ α ∈ γ, ∃ e ∈ D ^ α, range e = D

/-- The iterand Col(γ,<X) of Asperó and Karagila, Section 8, ordered by
extension. A condition at coordinate (i,x) takes its value in x. -/
noncomputable def levy (γ X : V) : V :=
  sep (℘ ((γ ×ˢ X) ×ˢ ⋃ˢ X)) (fun p => IsFunction p ∧ SmallDomain γ (domain p) ∧
    ∀ i x y, (⟨(⟨i,x⟩ₖ : V),y⟩ₖ : V) ∈ p → y ∈ x) (by unfold SmallDomain; definability)

theorem mem_levy {γ X p : V} : p ∈ levy γ X ↔ p ⊆ (γ ×ˢ X) ×ˢ ⋃ˢ X ∧
    IsFunction p ∧ SmallDomain γ (domain p) ∧ ∀ i x y, (⟨(⟨i,x⟩ₖ : V),y⟩ₖ : V) ∈ p → y ∈ x := by
  simp only [levy,mem_sep_iff,mem_power_iff]

theorem levy_empty {γ X : V} (positive : (∅ : V) ∈ γ) : (∅ : V) ∈ levy γ X := by
  apply mem_levy.mpr
  refine ⟨empty_subset _,inferInstance,?_,fun _ _ _ h => (not_mem_empty h).elim⟩
  simp only [domain_empty]
  exact ⟨∅,positive,∅,by simp,by simp⟩

theorem levy_insert {γ : Ordinal V} (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {X p i x y : V}
    (condition : p ∈ levy (γ : V) X) (hi : i ∈ (γ : V)) (hx : x ∈ X) (hy : y ∈ x)
    (fresh : (⟨i,x⟩ₖ : V) ∉ domain p) :
    insert (⟨(⟨i,x⟩ₖ : V),y⟩ₖ : V) p ∈ levy (γ : V) X := by
  obtain ⟨typed,fp,small,allowed⟩ := mem_levy.mp condition
  let k : V := ⟨i,x⟩ₖ
  letI := fp
  apply mem_levy.mpr
  refine ⟨fun z hz => ?_,IsFunction.insert p k y fresh,?_,fun j a v found => ?_⟩
  · rcases mem_insert.mp hz with rfl | old
    · exact mem_prod_iff.mpr ⟨k,mem_prod_iff.mpr ⟨i,hi,x,hx,rfl⟩,y,mem_sUnion_iff.mpr ⟨x,hx,hy⟩,rfl⟩
    · exact typed z old
  · obtain ⟨b,hb,e,fn,onto⟩ := small
    let β := (γ.ordinal.of_mem hb).toOrdinal
    letI := IsFunction.of_mem fn
    have newSlot : b ∉ domain e := by rw [domain_eq_of_mem_function fn]; exact mem_irrefl _
    let e' := insert (⟨b,k⟩ₖ : V) e
    letI : IsFunction e' := IsFunction.insert e b k newSlot
    have range' : range e' = insert k (domain p) := by rw [show range e' = insert k (range e) from range_insert,onto]
    have dom' : domain e' = SetTheory.succ b := by
      rw [show domain e' = insert b (domain e) from domain_insert,domain_eq_of_mem_function fn]
      rfl
    rw [domain_insert]
    exact ⟨β.succ,closed β hb,e',by
      change e' ∈ insert k (domain p) ^ SetTheory.succ b
      rw [← range',← dom']
      exact IsFunction.mem_function e',range'⟩
  · rcases mem_insert.mp found with eq | old
    · obtain ⟨ij,vy⟩ := kpair_inj eq
      obtain ⟨_,ax⟩ := kpair_inj ij
      simpa only [ax,vy] using hy
    · exact allowed j a v old

/-- A fresh coordinate is available without any choice of enumerations:
if every i in γ had been used, projecting the domain's short
enumeration would surject onto γ. -/
theorem levy_fresh_index {γ : Ordinal V} (cardinal : ∀ α ∈ (γ : V), ¬∃ f ∈ (γ : V) ^ α, range f = (γ : V))
    {X p : V} (condition : p ∈ levy (γ : V) X) (x : V) :
    ∃ i ∈ (γ : V), (⟨i,x⟩ₖ : V) ∉ domain p := by
  obtain ⟨typed,_,⟨a,ha,e,fn,onto⟩,_⟩ := mem_levy.mp condition
  by_contra! all
  let first (i : V) := kpair.π₁ (value e i)
  have defined : ℒₛₑₜ-function₁[V] first := by unfold first; definability
  let f := functionGraphOver a first defined
  have bounded (j : V) (hj : j ∈ a) : first j ∈ (γ : V) := by
    obtain ⟨y,entry⟩ := mem_domain_iff.mp ((mem_of_mem_functions fn (function_value_entry fn hj)).2)
    have inside := (kpair_mem_iff.mp (typed _ entry)).1
    obtain ⟨i,hi,t,_,shape⟩ := mem_prod_iff.mp inside
    simpa only [first,shape,kpair.π₁_kpair] using hi
  have ff : f ∈ (γ : V) ^ a := functionGraphOver_function _ _ _ _ bounded
  letI := IsFunction.of_mem fn
  apply cardinal a ha ⟨f,ff,?_⟩
  apply subset_antisymm (range_subset_of_mem_function ff)
  intro i hi
  obtain ⟨j,hit⟩ := mem_range_iff.mp (onto.symm ▸ all i hi)
  exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ j i).mpr
    ⟨(mem_of_mem_functions fn hit).1,by simp only [first,value_of_entry hit,kpair.π₁_kpair]⟩)

/-- The two dense requirements of a collapse column: fill a fixed slot
and put a fixed member of x somewhere in that column. -/
theorem levy_column_dense {γ : Ordinal V} (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (cardinal : ∀ α ∈ (γ : V), ¬∃ f ∈ (γ : V) ^ α, range f = (γ : V))
    {X p i x y : V} (condition : p ∈ levy (γ : V) X) (hi : i ∈ (γ : V)) (hx : x ∈ X) (hy : y ∈ x) :
    ∃ q ∈ levy (γ : V) X, p ⊆ q ∧ (⟨i,x⟩ₖ : V) ∈ domain q ∧
      ∃ j ∈ (γ : V), (⟨(⟨j,x⟩ₖ : V),y⟩ₖ : V) ∈ q := by
  by_cases seen : (⟨i,x⟩ₖ : V) ∈ domain p
  · obtain ⟨j,hj,fresh⟩ := levy_fresh_index cardinal condition x
    let q := insert (⟨(⟨j,x⟩ₖ : V),y⟩ₖ : V) p
    have valid := levy_insert closed condition hj hx hy fresh
    exact ⟨q,valid,fun _ h => mem_insert.mpr (.inr h),(by change (⟨i,x⟩ₖ : V) ∈ domain (insert _ p); rw [domain_insert]; exact mem_insert.mpr (.inr seen)),
      j,hj,mem_insert.mpr (.inl rfl)⟩
  · let q := insert (⟨(⟨i,x⟩ₖ : V),y⟩ₖ : V) p
    have entry : (⟨(⟨i,x⟩ₖ : V),y⟩ₖ : V) ∈ q := mem_insert.mpr (.inl rfl)
    exact ⟨q,levy_insert closed condition hi hx hy seen,fun _ h => mem_insert.mpr (.inr h),
      mem_domain_of_kpair_mem entry,i,hi,entry⟩

end OpenTuring.SetTheory.Forcing
