module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankRestriction
public import OpenTuring.Theory.I0.Iteration.Rank.RankCriticalHeight

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines cumulativeLevel_mono)
open OpenTuring.SetTheory.Coding.SetAssignments (PreservesSatisfaction preservesSatisfaction_defines at_iff_mem_kpair)

open OpenTuring.SetTheory.Coding.FormulaWords (preservesSatisfactionDef)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RankStatement OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Downward rank reflection with a captured parameter. The map fixes
every element below its critical rank, so it can fix an initial collapse
condition as well as its indexing cardinal. -/
@[expose] def CapturesRank (cut critical height A : V) : Prop :=
  ∃ b μ e a : V, IsOrdinal b ∧ IsOrdinal μ ∧ cut ∈ μ ∧ μ ∈ b ∧ b ∈ critical ∧
    e ∈ cumulativeLevel height ^ cumulativeLevel b ∧ PreservesSatisfaction (cumulativeLevel b) (cumulativeLevel height) e ∧
    value e μ = critical ∧ (∀ y ∈ cumulativeLevel μ, value e y = y) ∧ a ∈ cumulativeLevel b ∧ value e a = A

def capturesRankDef : SetTheorySemisentence 4 :=
  “cut critical height A. ∃ b μ e a, !IsOrdinal.dfn b ∧ !IsOrdinal.dfn μ ∧ cut ∈ μ ∧ μ ∈ b ∧ b ∈ critical ∧
    ∃ B T K, !cumulativeLevelDef B b ∧ !cumulativeLevelDef T height ∧ !cumulativeLevelDef K μ ∧
      !OpenTuring.SetTheory.Graphs.functionGraph e T B ∧ !preservesSatisfactionDef B T e ∧ !value.dfn critical e μ ∧
      (∀ y ∈ K, !value.dfn y e y) ∧ a ∈ B ∧ !value.dfn A e a”

theorem capturesRank_defines : ℒₛₑₜ-relation₄[V] CapturesRank via capturesRankDef := by
  exact .mk fun v => by simp [capturesRankDef,CapturesRank,IsOrdinal.defined.iff,cumulativeLevel_defines.iff,
    OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,preservesSatisfaction_defines.iff,value.defined.iff,Matrix.comp_vecCons',
    Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

private theorem compound_value {W f g : V} (ff : f ∈ W ^ W) (gf : g ∈ W ^ W) {x : V} (hx : x ∈ W) :
    value (compose f g) x = value g (value f x) := by
  letI := IsFunction.of_mem (compose_function ff gf)
  exact value_of_entry (kpair_mem_compose_iff.mpr ⟨_,function_value_entry ff hx,
    function_value_entry gf (mem_of_mem_functions ff (function_value_entry ff hx)).2⟩)

private theorem identity_value {W x : V} (hx : x ∈ W) : value (SetTheory.identity W) x = x :=
  value_of_entry (kpair_mem_identity_iff.mpr ⟨hx,rfl⟩)

/-- A finite power of the restriction agrees with the ambient elementary
map on each successive evaluation of any one standard formula. Only the
restriction graph, available in the set model, enters ordinal induction. -/
private theorem power_transfers {W g : V} {j : V → V} (elementary : Elementary (· ∈ ·) j)
    (gf : g ∈ W ^ W) (rep : ∀ x ∈ W, value g x = j x)
    {powers : V → V} (defP : ℒₛₑₜ-function₁[V] powers) (initial : powers 0 = SetTheory.identity W)
    (step : ∀ n ∈ (ω : V), powers (SetTheory.succ n) = compose (powers n) g)
    (typed : ∀ n ∈ (ω : V), powers n ∈ W ^ W)
    {k : Nat} (φ : SetTheorySemisentence k) (args : Fin k → V) (inside : ∀ i, args i ∈ W)
    (before : φ.Evalb args) : ∀ n ∈ (ω : V), φ.Evalb (fun i => value (powers n) (args i)) := by
  have expr : Defined (fun v : Fin k → V => φ.Evalb v) φ := .mk fun _ => Iff.rfl
  have pred : ℒₛₑₜ-predicate[V] (fun n => φ.Evalb (fun i => value (powers n) (args i))) :=
    Definable.substitution expr.to_definable (f := fun i e => value (powers (e 0)) (args i))
      (fun i => DefinableFunction₂.comp (F := value) defP (DefinableFunction.const (args i)))
  apply naturalNumber_induction (fun n => φ.Evalb (fun i => value (powers n) (args i))) pred
  · have same : (fun i => value (powers 0) (args i)) = args := funext fun i => by rw [initial,identity_value (inside i)]
    exact same.symm ▸ before
  · intro n hn ih
    have equal : (fun i => value (powers (SetTheory.succ n)) (args i)) = j ∘ fun i => value (powers n) (args i) := by
      funext i
      rw [step n hn,compound_value (typed n hn) gf (inside i)]
      exact rep _ (mem_of_mem_functions (typed n hn) (function_value_entry (typed n hn) (inside i))).2
    rw [equal]
    exact (SetTheoryMap.preserves elementary φ _).mp ih

/-- The internally finite powers of a rank map produce the small-source
embeddings needed for Woodin's local collapse argument. Reflection takes
place in the full ZF model containing the lower graph. -/
theorem rank_capture_of_critical_orbit (γ κ : Ordinal V) {W g s : V} (rank : W = cumulativeLevel γ.val)
    (below : κ < γ) (gf : g ∈ W ^ W) (coded : PreservesSatisfaction W W g)
    {j : V → V} (elementary : Elementary (· ∈ ·) j) (rep : ∀ x ∈ W, value g x = j x)
    (fix : ∀ x ∈ cumulativeLevel κ.val, j x = x)
    (first : znth s (0 : V) = κ.val) (orbit : ∀ n ∈ (ω : V), j (znth s n) = znth s (SetTheory.succ n))
    (cofinal : ∀ b ∈ γ.val, ∃ n ∈ (ω : V), b ∈ znth s n)
    {cut : V} (low : cut ∈ κ.val) (θ : Ordinal V) (target : κ < θ) (hi : θ < γ) {A : V} (inTarget : A ∈ cumulativeLevel θ.val) :
    CapturesRank cut κ.val θ.val A := by
  obtain ⟨F,d,zero,next,good⟩ := elementary_graph_powers gf coded
  have typed (n : V) (hn : n ∈ (ω : V)) := (good n hn).1
  let D := cumulativeLevel θ.val
  have ordIn {i : V} (hi : i ∈ γ.val) : i ∈ W := rank.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level γ i hi
  have kIn := ordIn below
  have θIn := ordIn hi
  have cutIn := ordIn (γ.ordinal.toIsTransitive.transitive κ.val below cut low)
  have dIn : D ∈ W := rank.symm ▸ OpenTuring.SetTheory.Rank.level_in_level γ hi
  have aIn : A ∈ W := rank.symm ▸ cumulativeLevel_mono (le_of_lt hi) A inTarget
  have critical : ∀ n ∈ (ω : V), value (F n) κ.val = znth s n := by
    apply naturalNumber_induction (fun n => value (F n) κ.val = znth s n) (by definability)
    · rw [zero,identity_value kIn,first]
    · intro n hn ih
      rw [next n hn,compound_value (typed n hn) gf kIn,rep _ (mem_of_mem_functions (typed n hn)
        (function_value_entry (typed n hn) kIn)).2,ih,orbit n hn]
  have fixed (x : V) (hx : x ∈ cumulativeLevel κ.val) : ∀ n ∈ (ω : V), value (F n) x = x := by
    have dom : x ∈ W := rank.symm ▸ cumulativeLevel_mono (le_of_lt below) x hx
    apply naturalNumber_induction (fun n => value (F n) x = x) (by definability)
    · rw [zero,identity_value dom]
    · intro n hn ih
      rw [next n hn,compound_value (typed n hn) gf dom,ih,rep x dom,fix x hx]
  obtain ⟨n,hn,larger⟩ := cofinal θ.val hi
  let T := value (F n) θ.val
  have thetaOrd : IsOrdinal T := (IsOrdinal.defined.iff _).mp (power_transfers elementary gf rep d zero next typed
    IsOrdinal.dfn ![θ.val] (fun i => by simpa only [Matrix.vec_single_eq_const] using θIn)
    ((IsOrdinal.defined.iff _).mpr θ.ordinal) n hn)
  have carries : value (F n) D = cumulativeLevel T := (cumulativeLevel_defines.iff _).mp
    (power_transfers elementary gf rep d zero next typed cumulativeLevelDef ![D,θ.val] (fun i => by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact dIn
      · exact θIn) ((cumulativeLevel_defines.iff _).mpr rfl) n hn)
  have atD : At (fun x y : V => x ∈ y) (F n) D (cumulativeLevel T) :=
    (at_iff_mem_kpair _ _ _).mpr (carries ▸ function_value_entry (typed n hn) dIn)
  have targetIn := (mem_of_mem_functions (typed n hn) ((at_iff_mem_kpair _ _ _).mp atD)).2
  have narrowed := restriction_to_image (good n hn).2 (typed n hn) (rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ)
    (OpenTuring.SetTheory.Rank.level_transitive θ) (OpenTuring.SetTheory.Rank.level_transitive thetaOrd.toOrdinal) dIn targetIn atD
  let h := (F n) ↾ D
  have actual {x : V} (hx : x ∈ D) : value h x = value (F n) x := by
    letI := IsFunction.of_mem narrowed.1
    have old := (rank.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ : IsTransitive W).transitive D dIn x hx
    exact value_of_entry (kpair_mem_restrict_iff.mpr ⟨function_value_entry (typed n hn) old,hx⟩)
  by_contra fail
  let args : Fin 4 → V := ![cut,κ.val,θ.val,A]
  have inside (i : Fin 4) : args i ∈ W := by
    have cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases cases i with rfl | rfl | rfl | rfl
    · exact cutIn
    · exact kIn
    · exact θIn
    · exact aIn
  have no : (∼capturesRankDef).Evalb args := by simpa using (show ¬capturesRankDef.Evalb args from
    fun found => fail ((capturesRank_defines.iff args).mp found))
  have transferred := power_transfers elementary gf rep d zero next typed (∼capturesRankDef) args inside no n hn
  have deny : ¬CapturesRank (value (F n) cut) (value (F n) κ.val) T (value (F n) A) := by
    intro found
    have positive := (capturesRank_defines.iff (fun i => value (F n) (args i))).mpr found
    exact (show ¬capturesRankDef.Evalb (fun i => value (F n) (args i)) by simpa using transferred) positive
  have kSmall : κ.val ∈ D := OpenTuring.SetTheory.Rank.ordinal_subset_level θ _ target
  exact deny ⟨θ.val,κ.val,h,A,θ.ordinal,κ.ordinal,(fixed cut (OpenTuring.SetTheory.Rank.ordinal_subset_level κ _ low) n hn).symm ▸ low,
    target,(critical n hn).symm ▸ larger,narrowed.1,narrowed.2,actual kSmall,
    fun x hx => (actual (cumulativeLevel_mono (le_of_lt target) x hx)).trans (fixed x hx n hn),inTarget,actual inTarget⟩

end OpenTuring.Theory.I0.Iteration
