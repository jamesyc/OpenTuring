module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec

/-! Pair closure as a set of an internal model. The iteration and its
induction use the model's own ω, including nonstandard indices. -/
@[expose] public section
namespace OpenTuring.SetTheory.PairHull
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def grow (A : V) : V := A ∪ {p∈℘ A; ∃ x∈A, ∃ y∈A, p=doubleton x y}
theorem mem_grow (A p : V) : p∈grow A ↔ p∈A ∨ ∃ x∈A, ∃ y∈A, p=doubleton x y := by
  simp only [grow,mem_union_iff,mem_sep_iff]
  apply or_congr_right
  apply and_iff_right_of_imp
  rintro ⟨x,hx,y,hy,same⟩
  rw [same,mem_power_iff]
  simp [subset_def,hx,hy]

def blueprint : NaturalNumberRec.Blueprint 1 where
  zero := “out A. out=A”
  succ := “out old n A. ∀ z, z∈out ↔ z∈old ∨ ∃ x∈old, ∃ y∈old, !doubleton.dfn z x y”
noncomputable def construction : NaturalNumberRec.Construction V blueprint where
  zero v := v 0
  succ _ _ old := grow old
  zero_defined := ⟨fun _ => by simp [blueprint]⟩
  succ_defined := ⟨fun v => by
    have spec : (∀ z, z∈v 0 ↔ z∈v 1 ∨ ∃ x∈v 1, ∃ y∈v 1, z=doubleton x y) ↔ v 0=grow (v 1) :=
      ⟨fun h => mem_ext_iff.mpr (fun z => (h z).trans (mem_grow _ z).symm),fun eq z => eq ▸ mem_grow _ z⟩
    simpa [blueprint] using spec⟩

noncomputable def level (n A : V) : V := construction.result ![A] n
instance level_definable : ℒₛₑₜ-function₂[V] level := by
  have defined : ℒₛₑₜ-function₂[V] level via blueprint.resultDef := ⟨fun v => by
    have params : (fun i : Fin 1 => v i.succ.succ) = ![v 2] := by
      funext i; have : i=0 := Subsingleton.elim _ _; subst i; rfl
    have spec := construction.result_defined.iff v
    change blueprint.resultDef.Evalb v ↔ v 0=construction.result (fun i => v i.succ.succ) (v 1) at spec
    change blueprint.resultDef.Evalb v ↔ v 0=construction.result ![v 2] (v 1)
    rw [params] at spec
    exact spec⟩
  exact defined.to_definable

theorem level_zero (A : V) : level 0 A=A := construction.result_zero ![A]
theorem level_succ {n : V} (hn : n∈(ω : V)) (A : V) : level (succ n) A=grow (level n A) :=
  construction.result_succ ![A] hn
theorem level_in_next {n : V} (hn : n∈(ω : V)) (A : V) : level n A⊆level (succ n) A := by
  intro x hx; rw [level_succ hn,mem_grow]; exact .inl hx

noncomputable def hull (A : V) : V := ⋃ˢ repl (fun n => level n A) (by definability) ω
theorem mem_hull (A x : V) : x∈hull A ↔ ∃ n∈(ω : V), x∈level n A := by
  simp only [hull,mem_sUnion_iff,repl_spec]
  exact ⟨fun ⟨_,⟨n,hn,rfl⟩,hx⟩ => ⟨n,hn,hx⟩,fun ⟨n,hn,hx⟩ => ⟨_,⟨n,hn,rfl⟩,hx⟩⟩

theorem subset_hull (A : V) : A⊆hull A := fun x hx =>
  (mem_hull A x).mpr ⟨0,zero_mem_ω,(level_zero A).symm ▸ hx⟩

theorem level_mono (A : V) : ∀ n∈(ω : V), ∀ m∈succ n, level m A⊆level n A := by
  apply naturalNumber_induction
  · definability
  · intro m hm
    have eq : m=0 := by simpa [mem_succ_iff,zero_def] using hm
    subst m; exact subset_refl _
  · intro n hn ih m hm
    rcases mem_succ_iff.mp hm with rfl|before
    · exact subset_refl _
    · exact subset_trans (ih m before) (level_in_next hn A)

theorem pair_mem {A x y : V} (hx : x∈hull A) (hy : y∈hull A) : doubleton x y∈hull A := by
  obtain ⟨n,hn,xn⟩ := (mem_hull A x).mp hx
  obtain ⟨m,hm,ym⟩ := (mem_hull A y).mp hy
  have build (k : V) (hk : k∈(ω : V)) (xk : x∈level k A) (yk : y∈level k A) : doubleton x y∈hull A :=
    (mem_hull A _).mpr ⟨succ k,ω_succ_closed hk,(level_succ hk A).symm ▸
      (mem_grow _ _).mpr (.inr ⟨x,xk,y,yk,rfl⟩)⟩
  rcases IsOrdinal.ω.trichotomy n hn m hm with less|same|more
  · exact build m hm (level_mono A m hm n (mem_succ_iff.mpr (.inr less)) x xn) ym
  · exact build n hn xn (same.symm ▸ ym)
  · exact build n hn xn (level_mono A n hn m (mem_succ_iff.mpr (.inr more)) y ym)

theorem induction (A : V) (P : V → Prop) (defined : ℒₛₑₜ-predicate P)
    (base : ∀ x∈A, P x) (step : ∀ x∈hull A, ∀ y∈hull A, P x → P y → P (doubleton x y)) :
    ∀ x∈hull A, P x := by
  have all : ∀ n∈(ω : V), ∀ x∈level n A, P x := by
    apply naturalNumber_induction
    · definability
    · simpa only [level_zero] using base
    · intro n hn ih x hx
      rw [level_succ hn,mem_grow] at hx
      rcases hx with old|⟨a,ha,b,hb,rfl⟩
      · exact ih x old
      · exact step a ((mem_hull A a).mpr ⟨n,hn,ha⟩) b ((mem_hull A b).mpr ⟨n,hn,hb⟩) (ih a ha) (ih b hb)
  intro x hx
  obtain ⟨n,hn,hx⟩ := (mem_hull A x).mp hx
  exact all n hn x hx

theorem unfold_hull (A x : V) : x∈hull A ↔ x∈A ∨ ∃ a∈hull A, ∃ b∈hull A, x=doubleton a b := by
  constructor
  · apply induction A (fun x => x∈A ∨ ∃ a∈hull A, ∃ b∈hull A, x=doubleton a b) (by definability)
    · exact fun _ h => .inl h
    · intro a ha b hb _ _; exact .inr ⟨a,ha,b,hb,rfl⟩
  · rintro (seed|⟨a,ha,b,hb,rfl⟩)
    · exact subset_hull A x seed
    · exact pair_mem ha hb

end OpenTuring.SetTheory.PairHull
