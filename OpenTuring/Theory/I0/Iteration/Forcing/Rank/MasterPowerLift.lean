module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterCodedLift
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.PowerCodeEvaluation

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem _root_.OpenTuring.SetTheory.MembershipEndEmbedding.map_weightedImage (e : MembershipEndEmbedding V W) {T X E F D : V} (fn : E ∈ X ^ T) :
    e.toEmbedding (weightedImage X E F D) =
      weightedImage (e.toEmbedding X) (e.toEmbedding E) (e.toEmbedding F) (e.toEmbedding D) := by
  let f := e.toEmbedding
  apply mem_ext_iff.mpr
  intro y
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := (e.mem_image_iff _ _).mp h
    obtain ⟨zx,a,p,pg,dec,edge⟩ := (weightedImage_reads X E F D z).mp hz
    exact (weightedImage_reads _ _ _ _ _).mpr ⟨(e.mem_iff _ _).mpr zx,f a,f p,(e.mem_iff _ _).mpr pg,
      (e.edge_iff D _ _).mpr dec,(e.edge_iff E _ _).mpr edge⟩
  · intro h
    obtain ⟨yx,a,p,pg,dec,edge⟩ := (weightedImage_reads _ _ _ _ _).mp h
    obtain ⟨z,zx,rfl⟩ := (e.mem_image_iff _ _).mp yx
    obtain ⟨q,qg,rfl⟩ := (e.mem_image_iff _ _).mp pg
    obtain ⟨b,_,rfl⟩ := (e.mem_image_iff a T).mp (mem_of_mem_functions (e.map_function fn) edge).1
    exact (e.mem_iff _ _).mpr ((weightedImage_reads X E F D z).mpr
      ⟨zx,b,q,qg,(e.edge_iff D _ _).mp dec,(e.edge_iff E _ _).mp edge⟩)

theorem _root_.OpenTuring.SetTheory.MembershipEndEmbedding.map_powerCodeValue (e : MembershipEndEmbedding V W)
    {T X E F P B s : V} (eval : E ∈ X ^ T) (pairs : P ∈ B ^ s) (code : V) :
    e.toEmbedding (powerCodeValue X E F P code) =
      powerCodeValue (e.toEmbedding X) (e.toEmbedding E) (e.toEmbedding F) (e.toEmbedding P) (e.toEmbedding code) := by
  letI := IsFunction.of_mem pairs
  letI := IsFunction.ofSubset P (P ↾ code) (restrict_subset _ _)
  have mapped := e.map_onto (IsFunction.mem_function (P ↾ code)) rfl
  rw [e.map_restriction pairs code] at mapped
  simp only [powerCodeValue]
  rw [e.map_weightedImage eval,mapped]

private theorem power_code_definable (X E F P : W) :
    ℒₛₑₜ-function₁[W] (powerCodeValue X E F P) := by
  let args : Fin 5 → (Fin 1 → W) → W := ![fun _ => X,fun _ => E,fun _ => F,fun _ => P,fun v => v 0]
  have defined : (ℒₛₑₜ).DefinableFunction (fun v : Fin 5 → W => powerCodeValue (v 0) (v 1) (v 2) (v 3) (v 4)) :=
    powerCodeValue_defines.to_definable
  exact DefinableFunction.substitution (f := args) defined (fun i =>
    Fin.cases (DefinableFunction.const X) (Fin.cases (DefinableFunction.const E)
      (Fin.cases (DefinableFunction.const F) (Fin.cases (DefinableFunction.const P)
        (Fin.cases (DefinableFunction.projection 0) fun t => t.elim0)))) i)

/-- The power-code presentation gives an actual set graph at λ+2 in
the larger model. Only the code map is required there as a set. -/
theorem strengthened_of_power_codes (e : MembershipEndEmbedding V W) {j : V → V}
    (elem : Elementary (· ∈ ·) j) (fixNat : ∀ i ∈ (ω : V), j i = i) (height : Ordinal W)
    {X E F P C T B a : V} (eval : E ∈ X ^ T) (pair : P ∈ B ^ a)
    (rank : e.toEmbedding (℘ X) = cumulativeLevel height.succ.succ.val)
    (fix : j (℘ X) = ℘ X) (choice : OrdinalChoice.HistoryChoice height.val) (moved : ∃ t ∈ ℘ X, j t ≠ t)
    (cover : ∀ x ∈ ℘ X, ∃ s ∈ C, powerCodeValue X E F P s = x)
    {k : W} (acts : ∀ s ∈ C, value k (e.toEmbedding s) = e.toEmbedding (j s)) :
    W↓[ℒₛₑₜ] ⊧ OrdinalChoice.strengthenedRank := by
  let f := e.toEmbedding
  let evalCode := powerCodeValue (f X) (f E) (f F) (f P)
  let imageCode (c : W) := powerCodeValue (f (j X)) (f (j E)) (f (j F)) (f (j P)) (value k c)
  have dEval : ℒₛₑₜ-function₁[W] evalCode := power_code_definable _ _ _ _
  have dImage : ℒₛₑₜ-function₁[W] imageCode :=
    DefinableFunction₁.comp (F := powerCodeValue (f (j X)) (f (j E)) (f (j F)) (f (j P)))
      (hF := power_code_definable _ _ _ _)
      (DefinableFunction₂.comp (F := value) (DefinableFunction.const k) (DefinableFunction.projection 0))
  have jEval := (SetTheoryMap.relation elem OpenTuring.SetTheory.Graphs.functionGraph_defines ![E,X,T]).mp eval
  have jPair := (SetTheoryMap.relation elem OpenTuring.SetTheory.Graphs.functionGraph_defines ![P,B,a]).mp pair
  apply strengthened_across_endEmbedding_codes e elem fixNat height rank fix choice moved (C := f C) evalCode imageCode dEval dImage
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (e.mem_image_iff _ _).mp hx
    obtain ⟨s,hs,code⟩ := cover y hy
    exact ⟨f s,(e.mem_iff _ _).mpr hs,(e.map_powerCodeValue eval pair s).symm.trans (congrArg f code)⟩
  · intro c hc y _ eq
    obtain ⟨s,hs,rfl⟩ := (e.mem_image_iff _ _).mp hc
    have data : powerCodeValue X E F P s = y :=
      e.toEmbedding.injective ((e.map_powerCodeValue eval pair s).trans eq)
    have moved := SetTheoryMap.preservesFunction elem powerCodeValue_defines ![X,E,F,P,s]
    change j (powerCodeValue X E F P s) = powerCodeValue (j X) (j E) (j F) (j P) (j s) at moved
    change powerCodeValue (f (j X)) (f (j E)) (f (j F)) (f (j P)) (value k (f s)) = f (j y)
    rw [acts s hs]
    exact (e.map_powerCodeValue jEval jPair (j s)).symm.trans (congrArg f (moved.symm.trans (congrArg j data)))

/-- The λ+2 coverage premise is discharged by the actual decision
codes of the small generic. The code action and the resulting set
graph are only required in the larger generic. -/
theorem strengthened_of_generic_power_codes [Countable V] {Q order one Y T m : V}
    (law : Iteration.OrderLaws Q order one) (G : GroundGeneric Q (Refines order))
    (qs : Q ⊆ Y) (ts : T ⊆ Y) (pair : m ∈ (Y ×ˢ Y) ^ Y) (onto : range m = Y ×ˢ Y) :
    letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
    let M := GenericExtension law.2.1 G law.1
    let f := check law.2.1 G law.1 one
    ∀ (e : MembershipEndEmbedding M W) (j : M → M) (X E F : M) (height : Ordinal W),
      Elementary (· ∈ ·) j → (∀ n ∈ (ω : M), j n = n) →
      (∀ z, z ∈ F ↔ ∃ p, G.holds p ∧ z = f p) →
      E ∈ X ^ f T → range E = X →
      e.toEmbedding (℘ X) = cumulativeLevel height.succ.succ.val →
      j (℘ X) = ℘ X → OrdinalChoice.HistoryChoice height.val → (∃ t ∈ ℘ X, j t ≠ t) →
      ∀ k : W, (∀ s ∈ ℘ Y, value k (e.toEmbedding (f s)) = e.toEmbedding (j (f s))) →
        W↓[ℒₛₑₜ] ⊧ OrdinalChoice.strengthenedRank := by
  letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
  let f := checkEmbedding law.2.1 G law.1 law.2.2.1 law.2.2.2
  dsimp only
  intro e j X E F height elem fixNat filter ef full rank fix choice moved k move
  have covers := powerCodeValue_covers law G qs ts pair onto F X E filter ef full
  refine strengthened_of_power_codes e elem fixNat height (F := F) ef (f.map_function pair)
    rank fix choice moved (C := f.toEmbedding (℘ Y)) ?_ (k := k) ?_
  · intro x hx
    obtain ⟨s,hs,eq⟩ := covers x hx
    exact ⟨f.toEmbedding s,(f.mem_iff _ _).mpr hs,eq⟩
  · intro s hs
    obtain ⟨z,hz,rfl⟩ := (f.mem_image _ _).mp hs
    exact move z hz

/-- Specialize the two-model construction to the generic lift of the
original elementary map. The code action needed in the larger
extension is only on checked ground subsets of the old carrier. -/
theorem strengthened_of_master_power_presentation [Countable V] {Q order one Y T m : V}
    (law : Iteration.OrderLaws Q order one) (G : GroundGeneric Q (Refines order))
    (qs : Q ⊆ Y) (ts : T ⊆ Y) (pair : m ∈ (Y ×ˢ Y) ^ Y) (onto : range m = Y ×ˢ Y)
    {j : V → V} (elem : Elementary (· ∈ ·) j) (fixQ : j Q = Q) (fixOrder : j order = order)
    (fixOne : j one = one) (master : ∀ p, G.holds p → G.holds (j p))
    (height : Ordinal V) (fixHeight : j height.val = height.val)
    (fixNat : ∀ n ∈ (ω : V), j n = n) (moved : ∃ a ∈ height.val, j a ≠ a) :
    letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
    let M := GenericExtension law.2.1 G law.1
    let f := check law.2.1 G law.1 one
    let h := ((checkEmbedding law.2.1 G law.1 law.2.2.1 law.2.2.2).map_ordinal height.val height.ordinal).toOrdinal
    let X := cumulativeLevel h.succ.val
    ∀ (e : MembershipEndEmbedding M W) (E F : M),
      (∀ z, z ∈ F ↔ ∃ p, G.holds p ∧ z = f p) → E ∈ X ^ f T → range E = X →
      let K := (e.map_ordinal h.val h.ordinal).toOrdinal
      e.toEmbedding (℘ X) = cumulativeLevel K.succ.succ.val → OrdinalChoice.HistoryChoice K.val →
      ∀ k : W, (∀ s ∈ ℘ Y, value k (e.toEmbedding (f s)) = e.toEmbedding (f (j s))) →
        W↓[ℒₛₑₜ] ⊧ OrdinalChoice.strengthenedRank := by
  letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
  let f := checkEmbedding law.2.1 G law.1 law.2.2.1 law.2.2.2
  let h := (f.map_ordinal height.val height.ordinal).toOrdinal
  let X := cumulativeLevel h.succ.val
  let L := genericLift law.2.1 G law.1 j elem fixQ fixOrder master
  dsimp only
  intro e E F filter Efn Eonto rank dc k action
  let K := (e.map_ordinal h.val h.ordinal).toOrdinal
  have elementary : Elementary (· ∈ ·) L := genericLift_elementary law.2.1 G law.1 j elem fixQ fixOrder master
  have atCheck (x : V) : L (f.toEmbedding x) = f.toEmbedding (j x) :=
    genericLift_check law.2.1 G law.1 j elem fixQ fixOrder master fixOne x
  have fixed : L h.val = h.val := (atCheck height.val).trans (congrArg f.toEmbedding fixHeight)
  have fixedNext : L h.succ.val = h.succ.val :=
    (SetTheoryMap.preservesFunction elementary succ.defined ![h.val]).trans (congrArg SetTheory.succ fixed)
  have fixedX : L X = X := by
    have moved := SetTheoryMap.preservesFunction elementary OpenTuring.SetTheory.Rank.cumulativeLevel_defines ![h.succ.val]
    exact moved.trans (congrArg cumulativeLevel fixedNext)
  have fixedPowers : L (℘ X) = ℘ X :=
    (SetTheoryMap.preservesFunction elementary power.defined ![X]).trans (congrArg (fun u => ℘ u) fixedX)
  have oldNat (n : GenericExtension law.2.1 G law.1) (hn : n ∈ (ω : GenericExtension law.2.1 G law.1)) : L n = n := by
    have checked : n ∈ f.toEmbedding (ω : V) := by rw [f.map_omega]; exact hn
    obtain ⟨u,hu,rfl⟩ := (f.mem_image _ _).mp checked
    exact (atCheck u).trans (congrArg f.toEmbedding (fixNat u hu))
  have nontriv : ∃ u ∈ ℘ X, L u ≠ u := by
    obtain ⟨a,ha,ne⟩ := moved
    have member : f.toEmbedding a ∈ X :=
      OpenTuring.SetTheory.Rank.cumulativeLevel_mono h.lt_succ.le _
        (OpenTuring.SetTheory.Rank.ordinal_subset_level h _ ((f.mem_iff _ _).mpr ha))
    refine ⟨f.toEmbedding a,mem_power_iff.mpr ((OpenTuring.SetTheory.Rank.level_transitive h.succ).transitive _ member),fun eq => ?_⟩
    exact ne (f.toEmbedding.injective ((atCheck a).symm.trans eq))
  exact strengthened_of_generic_power_codes law G qs ts pair onto e L X E F K elementary oldNat filter Efn Eonto
    rank fixedPowers dc nontriv k (fun s hs => (action s hs).trans (congrArg e.toEmbedding (atCheck s).symm))

end OpenTuring.SetTheory.Forcing
