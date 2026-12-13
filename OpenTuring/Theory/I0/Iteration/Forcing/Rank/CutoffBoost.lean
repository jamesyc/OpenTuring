module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.Cutoffs

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The collapse's columns enumerate all ordinals below the target
cutoff. Hence DC at the width supplies DC at every smaller target length,
even for rules which first occur in the collapse extension. -/
theorem levy_short_of_width (γ ν : Ordinal V) (one : (1 : V) ∈ γ.val) (reg : RegularLength γ.val)
    (K : GroundGeneric (levy γ.val (cumulativeLevel ν.val)) (Refines (extensionOrder (levy γ.val (cumulativeLevel ν.val))))) :
    let P := levy γ.val (cumulativeLevel ν.val)
    have pos : (0 : V) ∈ γ.val := γ.ordinal.toIsTransitive.transitive (1 : V) one _ (by simp)
    have inside := levy_empty (X := cumulativeLevel ν.val) (show (∅ : V) ∈ γ.val from pos)
    have top : ∀ p ∈ P, Refines (extensionOrder P) p ∅ := fun p hp => extensionOrder_iff.mpr ⟨hp,inside,empty_subset p⟩
    letI := generic_extension_zf (extensionOrder_trans P) K (extensionOrder_refl P) inside top
    let f := check (extensionOrder_trans P) K (extensionOrder_refl P) ∅
    HistoryChoice (f γ.val) → ∀ b ∈ f ν.val, HistoryChoice b := by
  let C := levy γ.val (cumulativeLevel ν.val)
  have pos : (0 : V) ∈ γ.val := γ.ordinal.toIsTransitive.transitive (1 : V) one _ (by simp)
  have inside : (∅ : V) ∈ C := levy_empty pos
  have top (p : V) (hp : p ∈ C) : Refines (extensionOrder C) p ∅ := extensionOrder_iff.mpr ⟨hp,inside,empty_subset _⟩
  let tr := extensionOrder_trans C
  let re := extensionOrder_refl C
  letI := generic_extension_zf tr K re inside top
  let j := checkEmbedding tr K re inside top
  have reads (p : V) (hp : p ∈ C) (q : V) (hq : q ∈ C) : Refines (extensionOrder C) p q ↔ q ⊆ p :=
    extensionOrder_iff.trans (by simp only [hp,hq,true_and])
  have cardinal (a : V) (ha : a ∈ γ.val) : ¬∃ s ∈ γ.val ^ a, range s = γ.val := by
    rintro ⟨s,fn,onto⟩
    obtain ⟨b,hb,bound⟩ := reg a ha s fn
    exact mem_irrefl b (bound b (onto.symm ▸ hb))
  let κ := (j.map_ordinal γ.val γ.ordinal).toOrdinal
  dsimp only
  intro dc b hb
  obtain ⟨α,hα,rfl⟩ := (j.mem_image_iff b ν.val).mp hb
  let β := (ν.ordinal.of_mem hα).toOrdinal
  by_cases empty : α = ∅
  · subst α
    change HistoryChoice (j.toEmbedding ∅)
    rw [j.map_empty]
    exact dc.mono (bot_le : (⊥ : Ordinal (GenericExtension tr K re)) ≤ κ)
  · obtain ⟨s,fn,onto⟩ := generic_levy_column tr K re inside top (X := cumulativeLevel ν.val) rfl reads
      (RankForcing.regular_length_succ_closed γ one reg) pos cardinal (OpenTuring.SetTheory.Rank.ordinal_subset_level ν α hα)
      (ne_empty_iff_isNonempty.mp empty)
    exact history_choice_of_length_surjection κ (j.map_ordinal α β.ordinal).toOrdinal fn onto dc

/-- Short DC can be read in either of two isomorphic membership models. -/
theorem short_equiv {M N : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    [SetStructure N] [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (e : M ≃ N) (edges : ∀ x y, x ∈ y ↔ e x ∈ e y) (a : M) :
    (∀ b ∈ a, HistoryChoice b) ↔ ∀ b ∈ e a, HistoryChoice b := by
  have eq : e ∘ ![a] = ![e a] := by funext i; exact Fin.cases rfl (fun j => j.elim0) i
  have moved := OpenTuring.FirstOrder.MembershipFragment.Formula.eval_equiv e (· ∈ ·) (· ∈ ·) edges shortChoiceExpr ![a]
  rw [eq] at moved
  exact (shortChoice_eval a).symm.trans (moved.trans (shortChoice_eval (e a)))

variable [Countable V] {Q o one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p) (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)

/-- It suffices to prove the DC-at-the-width boost in the actual iterand.
The forcing translation, change of presentation and extension to all
lengths below the cutoff then give Woodin's internal admissibility test. -/
theorem admissible_of_levy_boost (γ ν : Ordinal V) (before : γ < ν) (big : Inaccessible ν.val) (oneIn : (1 : V) ∈ γ.val)
    (boost : ∀ H : GroundGeneric Q (Refines o), letI := generic_extension_zf trans H refl inQ top
      let j := checkEmbedding trans H refl inQ top
      let g := (j.map_ordinal γ.val γ.ordinal).toOrdinal
      let n := (j.map_ordinal ν.val ν.ordinal).toOrdinal
      let C := levy g.val (cumulativeLevel n.val)
      have pos : (∅ : GenericExtension trans H refl) ∈ g.val := j.map_empty ▸ (j.mem_iff _ _).mpr
        (γ.ordinal.toIsTransitive.transitive _ oneIn _ (show (∅ : V) ∈ (1 : V) by simp [one_def']))
      have ci : (∅ : GenericExtension trans H refl) ∈ C := levy_empty pos
      have ct : ∀ p ∈ C, Refines (extensionOrder C) p ∅ := fun p hp => extensionOrder_iff.mpr ⟨hp,ci,empty_subset p⟩
      (∀ i ∈ g.val, HistoryChoice i) → RegularLength g.val ∧
        ∀ K : GroundGeneric C (Refines (extensionOrder C)), letI := generic_extension_zf (extensionOrder_trans C) K (extensionOrder_refl C) ci ct
          HistoryChoice (check (extensionOrder_trans C) K (extensionOrder_refl C) ∅ g.val)) :
    Admissible Q o one γ.val ν.val := by
  let A := rankLevyName Q o one γ.val ν.val
  have pos : (∅ : V) ∈ γ.val := γ.ordinal.toIsTransitive.transitive _ oneIn _ (by simp [one_def'])
  have named := rank_levy_name trans refl inQ top γ.val ν.val
  have emptyIn (H : GroundGeneric Q (Refines o)) : letI := generic_extension_zf trans H refl inQ top
      (∅ : GenericExtension trans H refl) ∈ (genericNameModel trans H refl).val A := by
    letI := generic_extension_zf trans H refl inQ top
    let j := checkEmbedding trans H refl inQ top
    rw [named H]
    exact levy_empty (j.map_empty ▸ (j.mem_iff _ _).mpr pos)
  have laws := successor_order_laws trans refl inQ top emptyIn
  refine ⟨big,before,fun old => (forcesShort_iff laws.2.1 laws.1 laws.2.2.1 laws.2.2.2 ν.val).mpr ?_⟩
  intro G
  obtain ⟨π,fn,first,mono,lift⟩ := successor_projection (A := A) trans refl inQ top
  obtain ⟨H,proj⟩ := G.project fn refl trans mono lift
  have initial (p : V) : H.holds p ↔ p ∈ Q ∧ ∃ u, G.holds u ∧ Refines o (kpair.π₁ u) p :=
    (proj p).trans (and_congr_right fun _ => exists_congr fun u => and_congr_right fun h => by rw [first _ (G.condition _ h)])
  letI := generic_extension_zf trans H refl inQ top
  letI := generic_extension_zf laws.2.1 G laws.1 laws.2.2.1 laws.2.2.2
  let j := checkEmbedding trans H refl inQ top
  let g := (j.map_ordinal γ.val γ.ordinal).toOrdinal
  let n := (j.map_ordinal ν.val ν.ordinal).toOrdinal
  obtain ⟨reg,dc⟩ := boost H ((forcesShort_iff trans refl inQ top γ.val).mp old H)
  have mappedOne : j.toEmbedding (1 : V) = (1 : GenericExtension trans H refl) := by simp only [one_def',j.map_singleton,j.map_empty]
  have positive : (1 : GenericExtension trans H refl) ∈ g.val := mappedOne ▸ (j.mem_iff _ _).mpr oneIn
  have compare := successor_extension trans refl inQ top emptyIn G H initial
  dsimp only at compare
  rw [named H] at compare
  obtain ⟨K,e,edges,oldCheck⟩ := compare
  let C := levy (check trans H refl one γ.val) (cumulativeLevel (check trans H refl one ν.val))
  have ci : (∅ : GenericExtension trans H refl) ∈ C := levy_empty (j.map_empty ▸ (j.mem_iff _ _).mpr pos)
  have ct (p : GenericExtension trans H refl) (hp : p ∈ C) := extensionOrder_iff.mpr ⟨hp,ci,empty_subset p⟩
  letI := generic_extension_zf (extensionOrder_trans C) K (extensionOrder_refl C) ci ct
  apply (short_equiv (M := GenericExtension laws.2.1 G laws.1)
    (N := GenericExtension (extensionOrder_trans C) K (extensionOrder_refl C)) e edges _).mpr
  rw [oldCheck ν.val]
  exact levy_short_of_width g n positive reg K (dc K)

end OpenTuring.SetTheory.Forcing.Iteration
