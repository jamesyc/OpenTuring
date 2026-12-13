module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Hulls.HullUncollapse
public import OpenTuring.Theory.I0.Iteration.Ultrapower.SeedElementarity

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def HullLiftAt (X history μ seed x y : V) : Prop :=
  ∃ f g, Admissible X f ∧ SeedValue X μ seed f x ∧ HullCoreAt X history g f ∧ SeedValue X μ seed g y

theorem hullLiftAt_definable (X history μ seed : V) : ℒₛₑₜ-relation[V] (HullLiftAt X history μ seed) := by
  have eligible := admissible_definable X
  have selected := seedValue_definable X μ seed
  letI := (hullCoreAt_defines (V := V)).to_definable
  unfold HullLiftAt
  definability

private theorem unique_description_in_range {M : Type} [SetStructure M] {j : M → M}
    (elementary : Elementary (· ∈ ·) j) {n : Nat} (schema : SetTheorySemisentence (n + 1))
    (params : Fin n → M) (available : ∀ i, params i ∈ Set.range j) (x : M)
    (unique : ∀ y, schema.Evalb (y :> params) ↔ y = x) : x ∈ Set.range j := by
  let args (i : Fin n) := Classical.choose (available i)
  have same : j ∘ args = params := funext fun i => Classical.choose_spec (available i)
  have existsImage : (∃¹ schema).Evalb params := by
    simpa only [Semiformula.Evalb.eq_1, Semiformula.eval_ex] using
      (show ∃ y, schema.Evalb (y :> params) from ⟨x, (unique x).mpr rfl⟩)
  have existsPre := (SetTheoryMap.preserves elementary (∃¹ schema) args).mpr (same.symm ▸ existsImage)
  obtain ⟨pre, truth⟩ : ∃ y, schema.Evalb (y :> args) := by
    simpa only [Semiformula.Evalb.eq_1, Semiformula.eval_ex] using existsPre
  have transfers := (SetTheoryMap.preserves elementary schema (pre :> args)).mp truth
  have assignment : j ∘ (pre :> args) = j pre :> params := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun same i
  exact ⟨pre, (unique (j pre)).mp (assignment ▸ transfers)⟩

private theorem fixes_carrier_graph {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {e : ConstructiblePoint X → ConstructiblePoint X} (elementary : Elementary (· ∈ ·) e)
    (fixed : e (basePoint X) = basePoint X) (each : ∀ p ∈ basePoint X, e p = p)
    (f : Representative X) (into : f.graph ∈ (basePoint X) ^ (basePoint X)) : f.image elementary fixed = f := by
  let C := basePoint X
  let B := C ×ˢ C
  have fixedB : e B = B := by
    have moved := SetTheoryMap.preservesFunction elementary prod.defined ![C,C]
    change e (C ×ˢ C) = e C ×ˢ e C at moved
    simpa only [B, C, fixed] using moved
  have fixes (p : ConstructiblePoint X) (hp : p ∈ B) : e p = p := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    have moved := SetTheoryMap.preservesFunction elementary kpair.defined ![a,b]
    change e (⟨a,b⟩ₖ : ConstructiblePoint X) = (⟨e a,e b⟩ₖ : ConstructiblePoint X) at moved
    rwa [each a ha, each b hb] at moved
  exact Representative.ext_graph (congrArg Subtype.val
    (fixes_subsets_of_fixed_set elementary B fixedB fixes f.graph (subset_prod_of_mem_function into)))

section Hull

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
variable [classModel : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X
local notation "E" => (fun (a b : Point) => a ∈ b)

include w closed clock pairs onto states

omit classModel in
private theorem Witness.hull_has_unique_description {k : Nat} (schema : SetTheorySemisentence (k + 1))
    (params : Fin k → Point) (members : ∀ i, FixedHullMember X history (params i).val) (x : Point)
    (unique : ∀ y, schema.Evalb (y :> params) ↔ y = x) : FixedHullMember X history x.val := by
  apply w.fixed_hull_closed_under_formula closed clock pairs onto states (lower schema id Empty.elim) x params members
  intro y
  have env : (Fin.cases y params : Fin (k + 1) → Point) = y :> params := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [env]
  change (lower schema id Empty.elim).eval (fun a b : Point => a ∈ b) (y :> params) ↔ y = x
  apply Iff.trans _ (unique y)
  simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using
    lower_eval (V := Point) schema id Empty.elim (y :> params)

private theorem Witness.hull_unique_seed_value {crit μ seed : V} (j : Witness height crit W X μ seed)
    (jClosed : OpenTuring.SetTheory.Rank.SuccClosed j.heightOrdinal.toOrdinal) (f : Representative X)
    (graphMem : FixedHullMember X history (j.classMap f.graph).val) :
    FixedHullMember X history (f.atSeed j.classMap_elementary j.classMap_carrier ⟨seed, j.proper⟩).val := by
  let s : Point := ⟨seed, j.proper⟩
  have hs := j.seed_mem_carrier jClosed
  have seedMem := w.fixed_hull_contains_base closed clock pairs onto states seed (mem_insert.mpr (.inr hs))
  let schema : SetTheorySemisentence 3 := “y f s. !atDef f s y”
  let params : Fin 2 → Point := ![j.classMap f.graph,s]
  have members (i : Fin 2) : FixedHullMember X history (params i).val := by
    fin_cases i
    · exact graphMem
    · exact seedMem
  apply w.hull_has_unique_description closed clock pairs onto states schema params members
  intro y
  have reads : schema.Evalb (y :> params) ↔ At E (j.classMap f.graph) s y := by
    simp [schema, params, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  exact reads.trans (f.atSeed_iff j.classMap_elementary j.classMap_carrier s hs y)

/-- The lift of the inverse hull collapse through one finite ultrapower
has exactly the hull class as its range. -/
theorem Witness.hull_uncollapse_lift {n crit : V} (hn : n ∈ (ω : V))
    (j : Witness height crit W X (kpair.π₁ (znth history n)) (kpair.π₂ (znth history n)))
    {e : Point ≃ FixedHullPoint X history} (eElementary : Elementary E (Subtype.val ∘ e))
    (eReads : ∀ p, HullCoreAt X history (e p).val.val p.val) :
    ∃ lift : Point → Point, Elementary E lift ∧
      (∀ p, p ∈ Set.range lift ↔ FixedHullMember X history p.val) ∧
      (∀ x y, HullLiftAt X history (kpair.π₁ (znth history n)) (kpair.π₂ (znth history n)) x.val y.val ↔ lift x = y) ∧
      ∀ x, lift (j.classMap x) = j.classMap (e x).val := by
  let C := basePoint X
  let s : Point := ⟨_, j.proper⟩
  let i : Point → Point := Subtype.val ∘ e
  have jClosed : OpenTuring.SetTheory.Rank.SuccClosed j.heightOrdinal.toOrdinal :=
    (show w.heightOrdinal.toOrdinal = j.heightOrdinal.toOrdinal from Ordinal.ext rfl) ▸ closed
  have hs : s ∈ C := j.seed_mem_carrier jClosed
  have carrier : i C = C := w.hull_uncollapse_fixes_carrier closed clock pairs onto states eReads (mem_insert.mpr (.inl rfl))
  have each (p : Point) (hp : p ∈ C) : i p = p :=
    w.hull_uncollapse_fixes_carrier closed clock pairs onto states eReads (mem_insert.mpr (.inr hp))
  have ontoSeed : Function.Surjective (Representative.atSeed j.classMap_elementary j.classMap_carrier s) := by
    intro y
    obtain ⟨f, result⟩ := j.proper_seed_generates jClosed y
    exact ⟨f, ((f.atSeed_iff j.classMap_elementary j.classMap_carrier s hs y).mp result).symm⟩
  obtain ⟨lift, elementary, liftRep⟩ := lift_fixed_carrier_embedding j.classMap_elementary eElementary j.classMap_carrier
    carrier each s hs ontoSeed
  have readsSeed (f : Representative X) (a : Point) :
      SeedValue X (kpair.π₁ (znth history n)) (kpair.π₂ (znth history n)) f.graph.val a.val ↔
        a = f.atSeed j.classMap_elementary j.classMap_carrier s :=
    (j.seedValue_iff f a).trans (f.atSeed_iff j.classMap_elementary j.classMap_carrier s hs a)
  have liftReads (x y : Point) :
      HullLiftAt X history (kpair.π₁ (znth history n)) (kpair.π₂ (znth history n)) x.val y.val ↔ lift x = y := by
    constructor
    · rintro ⟨f, g, hf, atX, mapF, atY⟩
      obtain ⟨r, rfl⟩ := (representative_eval X f).mp hf
      have gName := (w.hull_uncollapse_iff closed clock pairs onto states eReads r.graph g).mp mapF
      let image := r.image eElementary carrier
      have values := (readsSeed image y).mp (gName ▸ atY)
      exact (congrArg lift ((readsSeed r x).mp atX)).trans ((liftRep r).trans values.symm)
    · intro xy
      obtain ⟨r, hr⟩ := ontoSeed x
      let image := r.image eElementary carrier
      have values : y = image.atSeed j.classMap_elementary j.classMap_carrier s :=
        xy.symm.trans ((congrArg lift hr.symm).trans (liftRep r))
      exact ⟨r.graph.val, image.graph.val, (representative_eval X _).mpr ⟨r,rfl⟩,
        (readsSeed r x).mpr hr.symm, eReads r.graph, (readsSeed image y).mpr values⟩
  have liftOnImage (x : Point) : lift (j.classMap x) = j.classMap (i x) := by
    let rep := Representative.constant x
    have repConst (t : Point) (ht : t ∈ C) : At E rep.graph t x :=
      (rep.reads_value t x ht).mpr (Representative.constant_value (X := X) x t ht).symm
    have imageConst (t : Point) (ht : t ∈ C) : At E (rep.image eElementary carrier).graph t (i x) := by
      have edge := (SetTheoryMap.relation eElementary at_defines ![rep.graph,t,x]).mp (repConst t ht)
      change At E (i rep.graph) (i t) (i x) at edge
      rwa [each t ht] at edge
    have result := liftRep rep
    rwa [rep.atSeed_of_constant j.classMap_elementary j.classMap_carrier s hs x repConst,
      (rep.image eElementary carrier).atSeed_of_constant j.classMap_elementary j.classMap_carrier s hs (i x) imageConst] at result
  refine ⟨lift, elementary, fun p => ?_, liftReads, liftOnImage⟩
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨f, rfl⟩ := ontoSeed q
    rw [liftRep f]
    exact w.hull_unique_seed_value closed clock pairs onto states j jClosed (f.image eElementary carrier)
      (Witness.maps_fixed_hull_class j hn (e f.graph).property (j.classMap_at (i f.graph)))
  · intro member
    have fixes (a : Point) (inside : a ∈ C) : lift a = a := by
      obtain ⟨f, into, reads⟩ := j.proper_seed_represents_carrier jClosed a inside
      have result := (f.atSeed_iff j.classMap_elementary j.classMap_carrier s hs a).mp reads
      rw [result, liftRep, fixes_carrier_graph eElementary carrier each f into]
    have inRange (a : Point) (ha : FixedHullMember X history a.val) (fixed : FixedByIteration X history a.val) :
        a ∈ Set.range lift := by
      let x := e.symm ⟨a,ha⟩
      have atX : i x = a := congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
      refine ⟨j.classMap x, ?_⟩
      rw [liftOnImage x, atX]
      exact Subtype.ext (j.classMap_value a a.val (fixed n hn))
    obtain ⟨a, b, word, slot, code, length, fa, fb, hw, hs', hc, hl, read, unique⟩ := w.fixed_hull_has_description closed p member
    have aHull := w.fixed_hull_contains_parameters closed clock pairs onto states
      (p := a.val) ⟨a.property, fa.2⟩ a.val (mem_insert.mpr (.inl rfl))
    have bHull := w.fixed_hull_contains_parameters closed clock pairs onto states fb b.val (mem_insert.mpr (.inl rfl))
    let args : Fin 7 → Point := ![C,a,b,word,slot,code,length]
    have available (k : Fin 7) : args k ∈ Set.range lift := by
      fin_cases k
      · have fixedC : FixedByIteration X history X := fun m hm => by
          obtain ⟨_, state⟩ := (states m hm).2
          exact state.fixesCarrier
        have CMem := w.fixed_hull_contains_base closed clock pairs onto states X (mem_insert.mpr (.inl rfl))
        exact inRange C CMem fixedC
      · exact inRange a aHull fa.2
      · exact inRange b bHull fb.2
      · exact ⟨word, fixes word hw⟩
      · exact ⟨slot, fixes slot hs'⟩
      · exact ⟨code, fixes code hc⟩
      · exact ⟨length, fixes length hl⟩
    let schema : SetTheorySemisentence 8 := “x C a b w i c n. !fixedHullReadDef C a b w i c n x”
    apply unique_description_in_range elementary schema args available p
    intro y
    have parses : schema.Evalb (y :> args) ↔ FixedHullRead C a b word slot code length y := by
      simp [schema, args, fixedHullRead_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    exact parses.trans ⟨unique y, fun eq => eq.symm ▸ read⟩

end Hull
end OpenTuring.Theory.I0.Iteration
