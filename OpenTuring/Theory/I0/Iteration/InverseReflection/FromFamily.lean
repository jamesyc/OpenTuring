module
public import OpenTuring.SetTheory.Forcing.Ordinals
public import OpenTuring.Theory.I0.Iteration.InverseReflection.GenericCarrier
public import OpenTuring.Theory.I0.Iteration.InverseReflection.TargetHull

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Forcing OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
local notation "E" => (fun x y : V => x ∈ y)
attribute [local instance] stageSetStructure

set_option maxHeartbeats 1000000 in
/-- Freeze the tower family and read a fixed formula in the collapsed hull. -/
theorem reflect_test_from_family {A C D family chart γ : V}
    (small : IsTransitive A) (large : IsTransitive C) (tr : IsTransitive D) (cIn : C ∈ D)
    (omega : (ω : V) ∈ A) (γA : γ ∈ A) (γD : γ ∈ D) (chartFn : chart ∈ D ^ C) (live : IsNonempty family)
    (functions : ∀ k ∈ family, k ∈ C ^ A) (fixed : ∀ k ∈ family, value k γ = γ)
    (mem : ∀ k ∈ family, ∀ x ∈ A, ∀ y ∈ A, x ∈ y ↔ value k x ∈ value k y)
    (interpolation : PrefixInterpolation A C D family chart tr cIn)
    [Nonempty (Domain E D)] [(Domain E D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (φ : Formula 2) (bad : φ.eval (domainMem D) (![⟨C,cIn⟩,⟨γ,γD⟩] : Fin 2 → Domain E D))
    {result : Prop}
    (finish : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (j : MembershipEndEmbedding V M),
      (∀ ξ : Ordinal M, ∃ α : Ordinal V, j.toEmbedding α.val = ξ.val) →
      ∀ (T : M), IsTransitive T → (ω : M) ∈ T →
        ∀ (c a : Domain (fun x y : M => x ∈ y) T), c.val = j.toEmbedding A → a.val = j.toEmbedding γ →
          (letI : Nonempty (Domain (fun x y : M => x ∈ y) T) := ⟨c⟩;
            (Domain (fun x y : M => x ∈ y) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) →
          φ.eval (domainMem T) ![c,a] → result) : result := by
  classical
  let Q := freezingPoset A C family
  let O := extensionOrder Q
  let trans := extensionOrder_trans Q
  let refl := extensionOrder_refl Q
  have top : (∅ : V) ∈ Q := freezing_top live
  let greatest := fun p (hp : p ∈ Q) => extensionOrder_iff.mpr ⟨hp,top,empty_subset p⟩
  obtain ⟨G,_⟩ := ground_generic_exists top refl trans
  let M := GenericExtension trans G refl
  letI := generic_extension_zf trans G refl top greatest
  let j := checkEmbedding trans G refl top greatest
  let inc := j.toEmbedding
  obtain ⟨f,fn,read⟩ := generic_freezing_graph G functions live
  let src := Domain E A
  let ret := Domain E C
  have pick (a : src) : ∃ b : ret, value f (inc a.val) = inc b.val := by
    have entry := function_value_entry fn ((j.mem_iff _ _).mpr a.property)
    obtain ⟨b,hb,eq⟩ := (j.mem_image_iff _ C).mp (mem_of_mem_functions fn entry).2
    exact ⟨⟨b,hb⟩,eq⟩
  let old (a : src) : ret := (pick a).choose
  have agrees (a : src) : value f (inc a.val) = inc (old a).val := (pick a).choose_spec
  have records (a : src) (b : ret) : old a = b ↔ ∃ p, G.holds p ∧ (⟨a.val,b.val⟩ₖ : V) ∈ p := by
    letI := IsFunction.of_mem fn
    rw [← read]
    constructor
    · rintro rfl
      exact agrees a ▸ function_value_entry fn ((j.mem_iff _ _).mpr a.property)
    · intro e
      exact Subtype.ext (inc.injective ((agrees a).symm.trans (value_of_entry e)))
  have witness : WitnessRefinement A C family D chart := witnessRefinement_of_interpolation tr cIn functions chartFn interpolation
  let g := compose f (inc chart)
  let H := range g
  obtain ⟨sub,gFn,inside,truth⟩ := realized_elementary_range j chartFn fn old agrees
    (fun φ v => freezing_range_elementary G chartFn witness old records φ v)
  obtain ⟨⟨x,center⟩,left,right⟩ := generic_carrier_range G (carrierRefinement_of_interpolation tr cIn functions interpolation) old records
  have cH : inc C ∈ H := (inside _).mpr ⟨x,congrArg inc center.symm⟩
  have values (y : M) : y ∈ range f ↔ ∃ a : src, y = inc (old a).val := by
    letI := IsFunction.of_mem fn
    constructor
    · intro hy
      obtain ⟨x,e⟩ := mem_range_iff.mp hy
      have edgeValue : value f x = y := value_of_entry e
      obtain ⟨a,ha,eq⟩ := (j.mem_image_iff x A).mp (mem_of_mem_functions fn e).1
      let source : src := ⟨a,ha⟩
      have evaluated : value f x = inc (old source).val :=
        (congrArg (value f) eq).trans (agrees source)
      exact ⟨source,edgeValue.symm.trans evaluated⟩
    · rintro ⟨a,rfl⟩
      exact agrees a ▸ value_mem_range fn ((j.mem_iff _ _).mpr a.property)
  have slice : H ∩ inc C = range f := by
    apply mem_ext_iff.mpr
    intro y
    rw [mem_inter_iff,values]
    constructor
    · rintro ⟨h,yC⟩
      obtain ⟨a,rfl⟩ := (inside _).mp h
      obtain ⟨b,e⟩ := right a ((j.mem_iff _ _).mp yC)
      exact ⟨b,congrArg inc e.symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,e⟩ := left a
      exact ⟨(inside _).mpr ⟨b,congrArg inc e.symm⟩,(j.mem_iff _ _).mpr (old a).property⟩
  have γFixed : value f (inc γ) = inc γ := by
    let a : src := ⟨γ,γA⟩
    obtain ⟨p,hp,hit⟩ := (records a (old a)).mp rfl
    obtain ⟨k,hk,subset⟩ := (mem_freezingPoset.mp (G.condition p hp)).2.2
    letI := IsFunction.of_mem (functions k hk)
    exact (agrees a).trans (congrArg inc ((value_of_entry (subset _ hit)).symm.trans (fixed k hk)))
  have cmp (a : M) (ha : a ∈ inc A) (b : M) (hb : b ∈ inc A) : a ∈ b ↔ value f a ∈ value f b := by
    obtain ⟨u,hu,rfl⟩ := (j.mem_image_iff a A).mp ha
    obtain ⟨v,hv,rfl⟩ := (j.mem_image_iff b A).mp hb
    rw [agrees ⟨u,hu⟩,agrees ⟨v,hv⟩,j.mem_iff,j.mem_iff]
    exact generic_mem_iff G functions mem old records ⟨u,hu⟩ ⟨v,hv⟩
  let whole := checkSetEquiv j D
  have matchMem : ∀ a b, domainMem D a b ↔ domainMem (inc D) (whole a) (whole b) := checkSetEquiv_mem j D
  letI : Nonempty (Domain (fun a b : M => a ∈ b) (inc D)) := ⟨⟨inc C,(j.mem_iff _ _).mpr cIn⟩⟩
  letI : (Domain (fun a b : M => a ∈ b) (inc D))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ hσ => by
    have law := Formula.eval_equiv whole _ _ matchMem (lower σ id Empty.elim) (![] : Fin 0 → Domain E D)
    rw [show (whole : Domain E D → _) ∘ (![] : Fin 0 → Domain E D) = ![] from Subsingleton.elim _ _] at law
    exact (closed_eval (V := Domain (fun a b : M => a ∈ b) (inc D)) σ).mp (law.mp ((closed_eval (V := Domain E D) σ).mpr (Theory.models _ 𝗭𝗙 hσ)))⟩
  let args : Fin 2 → Domain E D := ![⟨C,cIn⟩,⟨γ,γD⟩]
  have trueIn := (Formula.eval_equiv whole _ _ matchMem φ args).mp bad
  have names : (whole : Domain E D → _) ∘ args = ![whole (args 0),whole (args 1)] := by funext i; fin_cases i <;> rfl
  rw [names] at trueIn
  obtain ⟨T,trT,c,a,cA,aγ,om,zfT,holds⟩ := collapse_test_of_hull (j.map_transitive tr) sub cH
    (j.map_transitive small) (j.map_transitive large) (by rw [← j.map_omega]; exact (j.mem_iff _ _).mpr omega)
    ((j.mem_iff _ _).mpr γA) fn γFixed slice cmp gFn rfl truth φ ((j.mem_iff _ _).mpr γD) trueIn
  exact finish M j (fun ξ => by
    obtain ⟨β,eq⟩ := generic_ordinal_is_ground trans refl top greatest G ξ.val ξ.ordinal
    exact ⟨β,eq.symm⟩) T trT om c a cA aγ zfT holds

set_option maxHeartbeats 1000000 in
/-- The fixed-sentence version of the generic hull comparison. The
interpolation assumption asks for an actual tail parameter hit at each
finite ground condition; it has no generic or stage-reflection clauses.
The smaller stage index is recovered in the original model. -/
theorem reflected_stage_from_family {A C D family chart γ : V}
    (small : IsTransitive A) (large : IsTransitive C) (tr : IsTransitive D) (cIn : C ∈ D)
    (omega : (ω : V) ∈ A) (γA : γ ∈ A) (γD : γ ∈ D) (chartFn : chart ∈ D ^ C) (live : IsNonempty family)
    (functions : ∀ k ∈ family, k ∈ C ^ A) (fixed : ∀ k ∈ family, value k γ = γ)
    (mem : ∀ k ∈ family, ∀ x ∈ A, ∀ y ∈ A, x ∈ y ↔ value k x ∈ value k y)
    (interpolation : PrefixInterpolation A C D family chart tr cIn)
    [Nonempty (Domain E D)] [(Domain E D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (bad : (lower locatedBadDef id Empty.elim).eval (domainMem D) (![⟨C,cIn⟩,⟨γ,γD⟩] : Fin 2 → Domain E D)) :
    ∃ ξ : Ordinal V, StageHasBadRule (⋃ˢ A) A γ (relativeConstructibleStage A ξ.val) := by
  refine reflect_test_from_family small large tr cIn omega γA γD chartFn live functions fixed mem
    interpolation (lower locatedBadDef id Empty.elim) bad ?_
  intro M _ _ _ j ordinals T trT omegaT c a atC atγ zfT holds
  have upper := bad_stage_of_test (j.map_transitive small) trT omegaT c a atC atγ zfT holds
  rw [← j.map_sUnion A] at upper
  exact descend_reflected_bad_stage j ordinals small upper

end OpenTuring.Theory.I0.Iteration.InverseReflection
