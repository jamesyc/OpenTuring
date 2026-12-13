module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularLimit
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterCoordinates

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto subset_retraction)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs FFL.FirstOrder.SetTheory.Replacement
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def activeImageEntry (one f p : V) : V :=
  ⟨checkName one (value f p),p⟩ₖ

private theorem activeImageEntry_definable (one f : V) :
    ℒₛₑₜ-function₁[V] (activeImageEntry one f) := by
  have := checkName_definable one
  unfold activeImageEntry
  definability

/-- The weight of each checked image is its source condition. -/
noncomputable def activeImageName (P one f : V) : V :=
  repl (activeImageEntry one f) (activeImageEntry_definable one f) P

private theorem activeImageName_entry (P one f z : V) :
    z ∈ activeImageName P one f ↔ ∃ p ∈ P, z = (⟨checkName one (value f p),p⟩ₖ : V) :=
  repl_spec (activeImageEntry_definable one f)

variable {P order one : V}
variable (tr : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric P (Refines order)) (re : ∀ p ∈ P, Refines order p p)

theorem activeImageName_reads (f : V) (z : GenericExtension tr G re) :
    z ∈ (genericNameModel tr G re).val (activeImageName P one f) ↔
      ∃ p, G.holds p ∧ z = check tr G re one (value f p) := by
  let N := genericNameModel tr G re
  change z ∈ N.val (activeImageName P one f) ↔ _
  rw [N.members]
  constructor
  · rintro ⟨x,q,hit,gq,rfl⟩
    obtain ⟨p,_,eq⟩ := (activeImageName_entry _ _ _ _).mp hit
    rcases kpair_inj eq with ⟨rfl,rfl⟩
    exact ⟨_,gq,rfl⟩
  · rintro ⟨p,gp,rfl⟩
    exact ⟨_,p,(activeImageName_entry _ _ _ _).mpr ⟨p,G.condition _ gp,rfl⟩,gp,rfl⟩

/-- A short enumeration of the bounding pool also enumerates the
active images, even though the full source forcing can be larger. -/
theorem activeImageName_chart (inside : one ∈ P) (top : ∀ p ∈ P, Refines order p one)
    {α A B u f : V} (image : f ∈ B ^ A)
    (factor : ∀ p, G.holds p → ∃ a ∈ A, value u p = value f a)
    (enumerates : letI := generic_extension_zf tr G re inside top
      let j := check tr G re one
      ∃ c ∈ j A ^ j α, range c = j A) :
    letI := generic_extension_zf tr G re inside top
    let C := (genericNameModel tr G re).val (activeImageName P one u)
    ∃ c ∈ C ^ (check tr G re one α), range c = C := by
  letI := generic_extension_zf tr G re inside top
  let j := checkEmbedding tr G re inside top
  let N := genericNameModel tr G re
  let C := N.val (activeImageName P one u)
  have small : C ⊆ j.toEmbedding (range f) := by
    intro z hz
    obtain ⟨p,gp,rfl⟩ := (activeImageName_reads tr G re _ z).mp hz
    obtain ⟨a,ha,eq⟩ := factor p gp
    have hit := mem_range_of_kpair_mem (function_value_entry image ha)
    exact (j.mem_iff _ _).mpr (eq.symm ▸ hit)
  have nonempty : IsNonempty C := by
    obtain ⟨p,hp⟩ := G.inhabited
    exact ⟨_,(activeImageName_reads tr G re _ _).mpr ⟨p,hp,rfl⟩⟩
  obtain ⟨c,cf,co⟩ := enumerates
  have map := j.map_function (mem_function_range_of_mem_function image)
  have onto := j.map_onto (mem_function_range_of_mem_function image) rfl
  obtain ⟨r,rf,ro⟩ := subset_retraction small nonempty
  exact ⟨_,compose_function (compose_function cf map) rf,compose_onto rf (compose_onto map co onto) ro⟩

end OpenTuring.SetTheory.Forcing

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] noncomputable def masterImage (g target p : V) : V :=
  pad target (value g (eraseEmpty p))

def masterImageDef : SetTheorySemisentence 4 :=
  “out graph target p. ∃ u v, !eraseEmptyDef u p ∧ !value.dfn v graph u ∧ !padDef out target v”

theorem masterImage_defines : ℒₛₑₜ-function₃[V] masterImage via masterImageDef :=
  .mk fun v => by simp [masterImageDef,masterImage,eraseEmpty_defines.iff,value.defined.iff,pad_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem masterImage_uniform_definable (g : V) : ℒₛₑₜ-function₂[V] (masterImage g) := by
  have dPad : ℒₛₑₜ-function₂[V] pad := pad_defines.to_definable
  have dErase : ℒₛₑₜ-function₁[V] eraseEmpty := eraseEmpty_defines.to_definable
  unfold masterImage
  definability

theorem masterImage_definable (g target : V) : ℒₛₑₜ-function₁[V] (masterImage g target) :=
  DefinableFunction₂.comp (hF := masterImage_uniform_definable g)
    (DefinableFunction.const target) (DefinableFunction.projection 0)

theorem masterImage_reads {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts g : V} (κ height : Ordinal V) (fit : κ ≤ height)
    (code : ∀ x ∈ cumulativeLevel height.val, value g x = j x)
    (direct : κ.val ∈ cuts) (small : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val)
    {p : V} (hp : p ∈ limitPoset steps cuts κ.val) :
    masterImage g (j κ.val) p = j p := by
  let E := eraseEmpty p
  have bounded : E ∈ cumulativeLevel height.val :=
    cumulativeLevel_mono fit _ (eraseEmpty_in_direct_rank κ direct small hp)
  have replay : j p = pad (j κ.val) (j E) := by
    have eq := SetTheoryMap.preservesFunction elem pad_defines ![κ.val,E]
    change j (pad κ.val E) = pad (j κ.val) (j E) at eq
    rwa [pad_eraseEmpty (mem_limit.mp hp).function] at eq
  change pad (j κ.val) (value g E) = j p
  rw [code E bounded,← replay]

private noncomputable def masterImageValue (g target t p : V) : V :=
  value (masterImage g target p) t

private theorem masterImageValue_definable (g target : V) : ℒₛₑₜ-function₂[V] (masterImageValue g target) := by
  have := masterImage_definable g target
  unfold masterImageValue
  definability

/-- Restoring the empty padding after applying the coded map gives
one ground operation for all image coordinates. -/
noncomputable def masterImageGraph (P target g t : V) : V :=
  parameterGraph (masterImageValue g target) (masterImageValue_definable g target) P t

theorem masterImageGraph_function (P target g t : V) :
    masterImageGraph P target g t ∈ range (masterImageGraph P target g t) ^ P := by
  apply parameterGraph_function
  intro p hp
  exact mem_range_of_kpair_mem ((parameterGraph_apply _ _ _ _ _ _).mpr ⟨hp,rfl⟩)

theorem masterImageGraph_value {P target g t p : V} (hp : p ∈ P) :
    value (masterImageGraph P target g t) p = value (masterImage g target p) t := by
  letI := IsFunction.of_mem (masterImageGraph_function P target g t)
  have edge : (⟨p,masterImageValue g target t p⟩ₖ : V) ∈ masterImageGraph P target g t :=
    (parameterGraph_apply _ _ _ _ _ _).mpr ⟨hp,rfl⟩
  exact value_of_entry edge

theorem masterImageGraph_reads {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts g : V} (κ height : Ordinal V) (fit : κ ≤ height)
    (code : ∀ x ∈ cumulativeLevel height.val, value g x = j x)
    (direct : κ.val ∈ cuts) (small : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val)
    {p t : V} (hp : p ∈ limitPoset steps cuts κ.val) :
    value (masterImageGraph (limitPoset steps cuts κ.val) (j κ.val) g t) p = value (j p) t :=
  (masterImageGraph_value hp).trans
    (congrArg (fun x : V => value x t) (masterImage_reads elem κ height fit code direct small hp))

noncomputable def masterFamily (P one target g t : V) : V :=
  activeImageName P one (masterImageGraph P target g t)

def masterFamilyDef : SetTheorySemisentence 6 :=
  “out P one target g t. ∀ z, z ∈ out ↔ ∃ p ∈ P, ∃ u v w y nm,
    !eraseEmptyDef u p ∧ !value.dfn v g u ∧ !padDef w target v ∧
    !value.dfn y w t ∧ !checksDef one y nm ∧ !kpair.dfn z nm p”

theorem masterFamily_defines : Defined
    (fun v : Fin 6 → V => v 0 = masterFamily (v 1) (v 2) (v 3) (v 4) (v 5)) masterFamilyDef := by
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [masterFamilyDef,masterFamily,activeImageName_entry,eraseEmpty_defines.iff,pad_defines.iff,
    value.defined.iff,checks_defines.iff,← checkName_iff,
    kpair.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  refine forall_congr' fun z => iff_congr Iff.rfl (exists_congr fun p => and_congr_right fun hp => ?_)
  simp only [masterImageGraph_value hp,masterImage]

variable {κ height : Ordinal V} {steps cuts order one : V}
local notation "P" => limitPoset steps cuts κ.val
variable (tr : ∀ a ∈ limitPoset steps cuts κ.val, ∀ b ∈ limitPoset steps cuts κ.val,
  ∀ c ∈ limitPoset steps cuts κ.val, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric (limitPoset steps cuts κ.val) (Refines order))
variable (re : ∀ p ∈ limitPoset steps cuts κ.val, Refines order p p)

theorem masterFamily_reads {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {g : V} (fit : κ ≤ height) (code : ∀ x ∈ cumulativeLevel height.val, value g x = j x)
    (direct : κ.val ∈ cuts) (small : ∀ a ∈ κ.val, value steps a ∈ cumulativeLevel κ.val)
    (t : V) (z : GenericExtension tr G re) :
    z ∈ (genericNameModel tr G re).val (masterFamily P one (j κ.val) g t) ↔
      ∃ p, G.holds p ∧ z = check tr G re one (value (j p) t) := by
  let column := masterImageGraph P (j κ.val) g t
  have first :
      z ∈ (genericNameModel tr G re).val (activeImageName P one column) ↔
        ∃ p, G.holds p ∧ z = check tr G re one (value column p) :=
    activeImageName_reads (order := order) (one := one) tr G re column z
  have same (p : V) (hp : G.holds p) : value column p = value (j p) t :=
    masterImageGraph_reads (steps := steps) (cuts := cuts) (g := g) (p := p) (t := t)
      elem κ height fit code direct small (G.condition _ hp)
  exact first.trans (exists_congr fun p => and_congr_right fun hp =>
    Iff.of_eq (congrArg (fun v : V => z = check tr G re one v) (same p hp)))

/-- Every row family has a short chart in the prefix extension once
all nonempty ground sets below its direct cutoff do. -/
theorem masterFamily_chart (inside : one ∈ P) (top : ∀ p ∈ P, Refines order p one)
    {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {g : V} (fit : κ ≤ height) (code : ∀ x ∈ cumulativeLevel height.val, value g x = j x)
    (direct : κ.val ∈ cuts) (small : ∀ a ∈ κ.val, value steps a ∈ cumulativeLevel κ.val)
    (oneIn : (1 : V) ∈ κ.val) {t : V} (ht : t ∈ j κ.val)
    (charts : letI := generic_extension_zf tr G re inside top
      let f := check tr G re one
      ∀ A ∈ cumulativeLevel κ.val, IsNonempty A →
        ∃ α ∈ κ.val, ∃ c ∈ f A ^ f α, range c = f A) :
    letI := generic_extension_zf tr G re inside top
    let f := check tr G re one
    let C := (genericNameModel tr G re).val (masterFamily P one (j κ.val) g t)
    ∃ α ∈ κ.val, ∃ c ∈ C ^ f α, range c = C := by
  letI := generic_extension_zf tr G re inside top
  let u := masterImageGraph P (j κ.val) g t
  have row (p : V) (hp : G.holds p) : value u p = value (j p) t :=
    masterImageGraph_reads (steps := steps) (cuts := cuts) (g := g) (p := p) (t := t)
      elem κ height fit code direct small (G.condition _ hp)
  rcases direct_image_coordinate_graph elem κ height fit code direct small ht with empty | ⟨b,_,A,hA,c,cf,edges⟩
  · let A := ({(∅ : V)} : V)
    have pin : (∅ : V) ∈ A := mem_singleton_iff.mpr rfl
    have rank : A ∈ cumulativeLevel κ.val := by
      apply (OpenTuring.SetTheory.Rank.mem_cumulativeLevel κ).mpr
      refine ⟨(1 : V),oneIn,fun z hz => ?_⟩
      obtain rfl := mem_singleton_iff.mp hz
      exact OpenTuring.SetTheory.Rank.ordinal_subset_level (⊥ : Ordinal V).succ _ (mem_succ_self _)
    obtain ⟨α,hα,chart⟩ := charts A rank ⟨∅,pin⟩
    letI := IsFunction.of_mem (identity_mem_function A)
    have reads : value (identity A) (∅ : V) = ∅ :=
      value_of_entry (kpair_mem_identity_iff.mpr ⟨pin,rfl⟩)
    exact ⟨α,hα,activeImageName_chart tr G re inside top (u := u) (identity_mem_function A)
      (fun p hp => ⟨∅,pin,(row p hp).trans ((empty p (G.condition _ hp)).trans reads.symm)⟩) chart⟩
  · obtain ⟨p,gp⟩ := G.inhabited
    have populated : IsNonempty A := ⟨p ↾ b,(mem_of_mem_functions cf (edges p (G.condition _ gp))).1⟩
    obtain ⟨α,hα,chart⟩ := charts A hA populated
    letI := IsFunction.of_mem cf
    exact ⟨α,hα,activeImageName_chart tr G re inside top (u := u) cf
      (fun q gq => let edge := edges q (G.condition _ gq)
        ⟨q ↾ b,(mem_of_mem_functions cf edge).1,(row q gq).trans (value_of_entry edge).symm⟩) chart⟩

end OpenTuring.SetTheory.Forcing.Iteration
