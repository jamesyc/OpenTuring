module
public import OpenTuring.Theory.I0.TransitiveEvaluation
public import OpenTuring.Theory.I0.WitnessTransport
public import OpenTuring.Theory.I0.ReverseRank
public import OpenTuring.Theory.I0.DerivedMeasure
public import OpenTuring.SetTheory.Classes.TransitiveClassRanks
public import OpenTuring.SetTheory.Classes.EndEmbeddingElementarity

/-! Preservation of the proper ultrapower witness under a rank-preserving end extension. -/
public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Classes (TransitiveClass)

namespace OpenTuring.Theory.I0
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Rank
open OpenTuring.SetTheory.Classes
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P

/-- The ultrafilter tests only constructible subsets. All these sets
are present in a transitive inner model with the same ordinals and base. -/
theorem ultrafilter_ascent (X U : Point) (transitive : IsTransitive X.val)
    (ords : ∀ α : Ordinal V, P (α : V)) (filter : ConstructibleUltrafilter X U) : ConstructibleUltrafilter X.val U.val := by
  have agrees := TransitiveClass.constructible_iff X transitive ords
  have present {x : V} (h : RelativeConstructible X.val x) : P x :=
    TransitiveClass.contains_constructible X transitive ords h
  let member (p : Point) (x : V) (hx : x ∈ p.val) : Point := ⟨x,TransitiveClass.mem p.property hx⟩
  refine ⟨filter.carrier,fun A hA => ?_,fun A hA B hB => ?_,fun A hA B ab bx known => ?_,fun A ax known => ?_⟩
  · let a := member U A hA
    obtain ⟨sub,known,nonempty⟩ := filter.confined a hA
    exact ⟨(TransitiveClass.subset_iff a X).mp sub,(agrees a).mp known,fun e =>
      nonempty (Subtype.ext (e.trans TransitiveClass.empty_val.symm))⟩
  · let a := member U A hA
    let b := member U B hB
    obtain ⟨c,hc,ca,cb⟩ := filter.intersection a hA b hB
    exact ⟨c.val,hc,(TransitiveClass.subset_iff c a).mp ca,(TransitiveClass.subset_iff c b).mp cb⟩
  · let a := member U A hA
    let b : Point := ⟨B,present known⟩
    exact filter.upward a hA b ((TransitiveClass.subset_iff a b).mpr ab) ((TransitiveClass.subset_iff b X).mpr bx) ((agrees b).mpr known)
  · let a : Point := ⟨A,present known⟩
    rcases filter.decides a ((TransitiveClass.subset_iff a X).mpr ax) ((agrees a).mpr known) with ha | ⟨b,hb,law⟩
    · exact .inl ha
    · exact .inr ⟨b.val,hb,fun t ht => law (member X t ht) ht⟩

private theorem map_reads {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (X U x y : M) :
    MapAt X U x y ↔ RelativeConstructible X x ∧ ∃ f : M, Admissible X f ∧
      (∀ t ∈ X, ⟨t,x⟩ₖ ∈ f) ∧ ValueAt X U f y := by
  simp [MapAt,ultrapowerEmbeddingDef,Admissible,ValueAt,at_defines.iff,relativeConstructible_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem map_iff_inner (X U x : Point) (transitive : IsTransitive X.val)
    (ords : ∀ α : Ordinal V, P α.val) (collapse : realizesUltrapowerDef.Evalb ![X,U]) (y : V) :
    MapAt X.val U.val x.val y ↔ ∃ z : Point, z.val = y ∧ MapAt X U x z := by
  have values := (transitive_ultrapower X U transitive ords collapse).2
  have built := TransitiveClass.constructible_iff X transitive ords
  have ad := fun f => class_admissible_iff X f transitive ords
  constructor
  · intro mapped
    obtain ⟨known, f, ok, constant, result⟩ := (map_reads _ _ _ _).mp mapped
    let g : Point := ⟨f, admissible_in_class X transitive ords ok⟩
    have eligible := (ad g).mpr ok
    obtain ⟨z, rfl, hit⟩ := (values g eligible y).mp result
    exact ⟨z, rfl, (map_reads _ _ _ _).mpr ⟨(built x).mpr known, g, eligible,
      fun t ht => (TransitiveClass.entry_iff g t x).mpr (constant t.val ht), hit⟩⟩
  · rintro ⟨z, rfl, mapped⟩
    obtain ⟨known, f, ok, constant, result⟩ := (map_reads _ _ _ _).mp mapped
    refine (map_reads _ _ _ _).mpr ⟨(built x).mp known, f.val, (ad f).mp ok, ?_,
      (values f ok z.val).mpr ⟨z, rfl, result⟩⟩
    intro t ht
    let a : Point := ⟨t, TransitiveClass.mem X.property ht⟩
    exact (TransitiveClass.entry_iff f a x).mp (constant a ht)

private theorem restrict_ascent {X U d e g : Point} (transitive : IsTransitive X.val)
    (ords : ∀ α : Ordinal V, P (α : V)) (collapse : realizesUltrapowerDef.Evalb ![X,U])
    (restricts : Restricts X U d e g) : Restricts X.val U.val d.val e.val g.val := by
  have fn := (TransitiveClass.function_iff g d e).mp restricts.1
  refine ⟨fn,fun x hx y => ?_⟩
  let a : Point := ⟨x,TransitiveClass.mem d.property hx⟩
  rw [map_iff_inner X U a transitive ords collapse]
  constructor
  · intro hit
    have hy := (mem_of_mem_functions fn hit).2
    let b : Point := ⟨y,TransitiveClass.mem e.property hy⟩
    exact ⟨b,rfl,(restricts.2 a hx b).mp ((TransitiveClass.entry_iff g a b).mpr hit)⟩
  · rintro ⟨b,rfl,hit⟩
    exact (TransitiveClass.entry_iff g a b).mp ((restricts.2 a hx b).mpr hit)

/-- If a forcing extension preserves the lower rank and its successor
at the old witness, the same parameters witness the exact proper I₀
axiom there. The inner ZF model is transitive and contains all ordinals. -/
theorem Witness.ascends_at_limit {height κ W X U graph : Point} (w : Witness height κ W X U graph)
    (γ : Ordinal V) (limit : ∀ α < γ, α.succ < γ) (oldHeight : height.val = (γ : V))
    (lower : W.val = cumulativeLevel (γ : V)) (carrier : X.val = cumulativeLevel (γ.succ : V))
    (ords : ∀ α : Ordinal V, P (α : V)) : Witness height.val κ.val W.val X.val U.val graph.val := by
  have transitive : IsTransitive X.val := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have filter := (constructibleUltrafilter_eval X U).mp w.ultrafilter
  have map (a b : Point) : MapAt X.val U.val a.val b.val ↔ MapAt X U a b := by
    rw [map_iff_inner X U a transitive ords w.collapse]
    exact ⟨fun ⟨z,eq,hit⟩ => (Subtype.ext eq : z = b) ▸ hit,fun hit => ⟨b,rfl,hit⟩⟩
  have stages (a : Point) (ha : IsOrdinal a.val) :
      (relativeConstructibleStage X a).val = relativeConstructibleStage X.val a.val :=
    TransitiveClass.stage_val X transitive a ((TransitiveClass.ordinal_iff a).mpr ha)
  refine ⟨oldHeight.symm ▸ even_of_succ_closed γ limit,(TransitiveClass.ordinal_iff κ).mp w.criticalOrdinal,w.below,
    oldHeight.symm ▸ lower,oldHeight.symm ▸ carrier,(constructibleUltrafilter_eval _ _).mpr (ultrafilter_ascent X U transitive ords filter),
    (transitive_ultrapower X U transitive ords w.collapse).1,(map X X).mpr w.fixesCarrier,(map height height).mpr w.fixesHeight,
    fun hit => w.movesCritical ((map κ κ).mp hit),fun i hi => ?_,restrict_ascent transitive ords w.collapse w.restriction,
    (TransitiveClass.constructible_iff X transitive ords graph).mp w.proper,(stage_graphs _ _).mpr ?_⟩
  · let a : Point := ⟨i,TransitiveClass.mem κ.property hi⟩
    exact (map a a).mpr (w.fixesBelow a hi)
  · intro a ha
    let t : Point := ⟨a,ords ha.toOrdinal⟩
    obtain ⟨b,g,hb,image,stage,rest,pres⟩ := (stage_graphs X U).mp w.stages t ((TransitiveClass.ordinal_iff t).mpr ha)
    have ambientOrd := (TransitiveClass.ordinal_iff b).mp hb
    refine ⟨b.val,g.val,ambientOrd,(map t b).mpr image,?_,?_,?_⟩
    · simpa only [stages t ha,stages b ambientOrd] using (map _ _).mpr stage
    · simpa only [stages t ha,stages b ambientOrd] using restrict_ascent transitive ords w.collapse rest
    · simpa only [stages t ha,stages b ambientOrd] using ((preservesSatisfaction_defines.iff ![(relativeConstructibleStage X t).val,(relativeConstructibleStage X b).val,g.val]).mpr (TransitiveClass.inclusion.map_preservesSatisfaction rest.1 ((preservesSatisfaction_defines.iff ![relativeConstructibleStage X t,relativeConstructibleStage X b,g]).mp pres)))

/-- The no-new-subsets conclusion for the ground lower rank suffices
for preservation of the entire I₀ axiom, including the computed ranks. -/
theorem Witness.ascends_of_no_new_subsets {height κ W X U graph : Point} (w : Witness height κ W X U graph)
    (γ : Ordinal V) (limit : ∀ α < γ, α.succ < γ) (oldHeight : height.val = (γ : V))
    (ords : ∀ α : Ordinal V, P (α : V)) (closed : ∀ z ⊆ W.val, P z) :
    Witness height.val κ.val W.val X.val U.val graph.val := by
  have same : height = (⟨γ,ords γ⟩ : Point) := Subtype.ext oldHeight
  have next : SetTheory.succ height = (⟨γ.succ,ords γ.succ⟩ : Point) :=
    Subtype.ext ((TransitiveClass.succ_val height).trans (congrArg SetTheory.succ oldHeight))
  have ground : W = cumulativeLevel (⟨γ,ords γ⟩ : Point) := w.lowerLevel.trans (congrArg cumulativeLevel same)
  have all : ∀ z ⊆ (cumulativeLevel (⟨γ,ords γ⟩ : Point)).val, P z := by rwa [← ground]
  have agrees := TransitiveClass.cumulativeLevel_val_of_no_new_subsets γ ords all
  exact w.ascends_at_limit γ limit oldHeight ((congrArg Subtype.val ground).trans (agrees γ (le_of_lt γ.lt_succ)))
    ((congrArg Subtype.val (w.carrier.trans (congrArg cumulativeLevel next))).trans (agrees γ.succ le_rfl)) ords

variable {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A membership end embedding with definable ground image preserves the
specified proper witness when the outer model has no new ordinals and no
new subsets of the old lower rank. This form applies directly to checks
in a forcing quotient whose ground is a relative constructible class. -/
theorem end_embedding_preserves_i0 (j : MembershipEndEmbedding V M) {P : M → Prop}
    [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (image : ∀ z : M, P z ↔ ∃ a : V, z = j.toEmbedding a)
    (ordinals : ∀ β : Ordinal M, ∃ α : Ordinal V, (β : M) = j.toEmbedding (α : V))
    {height κ W X U g : V} (w : Witness height κ W X U g)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal)
    (noNew : ∀ A ⊆ j.toEmbedding W, ∃ B ⊆ W, A = j.toEmbedding B) :
    Witness (j.toEmbedding height) (j.toEmbedding κ) (j.toEmbedding W) (j.toEmbedding X) (j.toEmbedding U) (j.toEmbedding g) := by
  let lift (a : V) : Subtype P := ⟨j.toEmbedding a,(image _).mpr ⟨a,rfl⟩⟩
  have onto (z : Subtype P) : ∃ a, lift a = z := by
    obtain ⟨a,eq⟩ := (image z.val).mp z.property
    exact ⟨a,Subtype.ext eq.symm⟩
  let e := Equiv.ofBijective lift ⟨fun a b eq => j.toEmbedding.injective (congrArg Subtype.val eq),onto⟩
  have internal := Witness.of_membership_equiv e (fun a b => (j.mem_iff a b).symm) w
  let γ := (j.map_ordinal height w.heightOrdinal).toOrdinal
  have closed' : ∀ α < γ, α.succ < γ := by
    intro β before
    obtain ⟨a,ha,eq⟩ := (j.mem_image_iff (β : M) height).mp before
    let δ := (w.heightOrdinal.of_mem ha).toOrdinal
    have moved := (j.mem_iff (SetTheory.succ a) height).mpr (closed δ ha)
    change SetTheory.succ (β : M) ∈ j.toEmbedding height
    rw [eq,← j.map_succ]
    exact moved
  have hasOrd (β : Ordinal M) : P (β : M) := by
    obtain ⟨α,eq⟩ := ordinals β
    exact (image _).mpr ⟨α,eq⟩
  apply internal.ascends_of_no_new_subsets γ closed' rfl hasOrd
  intro z sub
  obtain ⟨a,_,eq⟩ := noNew z sub
  exact (image z).mpr ⟨a,eq⟩

end OpenTuring.Theory.I0
