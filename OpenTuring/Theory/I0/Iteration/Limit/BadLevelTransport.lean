module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.LeastBadPoint

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem leastLevel_read {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (s D b : ConstructiblePoint X) :
    InConstructible X leastBadHullLevelDef ![X,s.val,D.val,b.val] ↔ LeastBadHullLevel (basePoint X) s D b := by
  let v := ![basePoint X,s,D,b]
  have eq : (fun i : Fin 4 => (v i).val) = ![X,s.val,D.val,b.val] := by funext i; fin_cases i <;> rfl
  rw [← eq]
  exact (inConstructible_iff leastBadHullLevelDef v).trans (leastBadHullLevel_defines.iff v)

/-- Follow the least bad level and a trace through every finite iterate
from its starting time. The induction takes place on the model's own ω. -/
theorem transport_bad_level {height W X history n f : V}
    (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
    (hn : n ∈ (ω : V)) (D : ConstructiblePoint X) (fixed : FixedByIteration X history D.val)
    (points : ∀ k ∈ (ω : V), RelativeConstructible X (znth f k))
    (steps : ∀ k ∈ (ω : V), n ⊆ k → MapAt X (kpair.π₁ (znth history k)) (znth f k) (znth f (SetTheory.succ k))) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let seed (i : V) (hi : i ∈ (ω : V)) : Point :=
      ⟨kpair.π₂ (znth history i), ((each i hi).1.2.choose_spec).proper⟩
    ∀ level : Point, LeastBadHullLevel (basePoint X) (seed n hn) D level →
      (⟨znth f n,points n hn⟩ : Point) ∈ cumulativeLevel level →
      ∀ (m : V) (hm : m ∈ (ω : V)), n ⊆ m → ∃ b : Point, LeastBadHullLevel (basePoint X) (seed m hm) D b ∧
        (⟨znth f m,points m hm⟩ : Point) ∈ cumulativeLevel b := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let seed (k : V) (hk : k ∈ (ω : V)) : Point := ⟨_,((each k hk).1.2.choose_spec).proper⟩
  let valAt (k : V) (hk : k ∈ (ω : V)) : Point := ⟨_,points k hk⟩
  dsimp only
  intro level least inside
  let P (k : V) := n ⊆ k → ∃ b, RelativeConstructible X b ∧
    InConstructible X leastBadHullLevelDef ![X,kpair.π₂ (znth history k),D.val,b] ∧
    InConstructible X levelMemberDef ![znth f k,b]
  have defined : ℒₛₑₜ-predicate[V] P := by
    letI := (relativeConstructible_defines (V := V)).to_definable
    let args : Fin 4 → (Fin 2 → V) → V := ![fun _ => X,fun v => kpair.π₂ (znth history (v 1)),fun _ => D.val,fun v => v 0]
    have fields (j : Fin 4) : (ℒₛₑₜ).DefinableFunction (args j) := by fin_cases j <;> simp only [args] <;> definability
    have read := Definable.substitution (f := args) (inConstructible_definable X leastBadHullLevelDef) fields
    let slots : Fin 2 → (Fin 2 → V) → V := ![fun v => znth f (v 1),fun v => v 0]
    have indices (j : Fin 2) : (ℒₛₑₜ).DefinableFunction (slots j) := by fin_cases j <;> simp only [slots] <;> definability
    have rank := Definable.substitution (f := slots) (inConstructible_definable X levelMemberDef) indices
    have present : ℒₛₑₜ-predicate[V] (RelativeConstructible X) :=
      DefinableRel.comp (P := RelativeConstructible) (DefinableFunction.const X) (DefinableFunction.projection 0)
    have bound : ℒₛₑₜ-predicate[V] (fun k => n ⊆ k) :=
      letI := (Subset.defined_isSubsetOf (V := V)).to_definable
      DefinableRel.comp (P := Subset) (DefinableFunction.const n) (DefinableFunction.projection 0)
    have readVec (v : Fin 2 → V) : (fun i => args i v) = ![X,kpair.π₂ (znth history (v 1)),D.val,v 0] := by
      funext i; fin_cases i <;> rfl
    have rankVec (v : Fin 2 → V) : (fun i => slots i v) = ![znth f (v 1),v 0] := by
      funext i; fin_cases i <;> rfl
    have read' : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => InConstructible X leastBadHullLevelDef ![X,kpair.π₂ (znth history (v 1)),D.val,v 0]) :=
      read.of_iff fun v => by rw [readVec v]
    have rank' : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => InConstructible X levelMemberDef ![znth f (v 1),v 0]) :=
      rank.of_iff fun v => by rw [rankVec v]
    exact bound.imp (Definable.exs (R := fun v b => RelativeConstructible X b ∧
      InConstructible X leastBadHullLevelDef ![X,kpair.π₂ (znth history (v 0)),D.val,b] ∧
      InConstructible X levelMemberDef ![znth f (v 0),b]) ((present.retraction ![0]).and (read'.and rank')))
  have first : P n := fun _ => ⟨level.val,level.property,(leastLevel_read (seed n hn) D level).mpr least,
    (in_class_level_iff (valAt n hn) level).mpr inside⟩
  have all : ∀ k ∈ (ω : V), P k := by
    apply naturalNumber_induction P defined
    · intro sub
      have eq : n = (0 : V) := subset_antisymm sub (by simpa only [zero_def] using empty_subset n)
      exact eq ▸ first (subset_refl n)
    · intro k hk prev after
      rcases natural_below_successor hn hk after with same | before
      · exact same ▸ first (subset_refl n)
      obtain ⟨b,hb,leastB,atB⟩ := prev before
      let l : Point := ⟨b,hb⟩
      let j := (each k hk).1.2.choose_spec
      have sj : j.classMap (seed k hk) = seed (SetTheory.succ k) (ω_succ_closed hk) :=
        Subtype.ext (j.classMap_value _ _ (each k hk).2.2.1)
      have xj : j.classMap (valAt k hk) = valAt (SetTheory.succ k) (ω_succ_closed hk) :=
        Subtype.ext (j.classMap_value _ _ (steps k hk before))
      have levelImage := least_bad_hull_level_moves j.classMap_elementary j.classMap_carrier
        (Subtype.ext (j.classMap_value D D.val (fixed k hk))) ((leastLevel_read (seed k hk) D l).mp leastB)
      rw [sj] at levelImage
      have member := (OpenTuring.FirstOrder.MembershipFragment.Elementary.mem_iff j.classMap_elementary _ _).mp
        ((in_class_level_iff (valAt k hk) l).mp atB)
      have computes : j.classMap (cumulativeLevel l) = cumulativeLevel (j.classMap l) :=
        SetTheoryMap.preservesFunction j.classMap_elementary cumulativeLevel_defines ![l]
      rw [xj, computes] at member
      exact ⟨(j.classMap l).val,(j.classMap l).property,(leastLevel_read _ D _).mpr levelImage,
        (in_class_level_iff _ _).mpr member⟩
  intro m hm after
  obtain ⟨b,hb,leastB,atB⟩ := all m hm after
  let l : Point := ⟨b,hb⟩
  exact ⟨l,(leastLevel_read (seed m hm) D l).mp leastB,(in_class_level_iff (valAt m hm) l).mp atB⟩

end OpenTuring.Theory.I0.Iteration
