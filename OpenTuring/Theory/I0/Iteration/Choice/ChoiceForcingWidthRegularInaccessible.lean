module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularCover

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto definable_ordinal_selector)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs RankForcing
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (re : ∀ p ∈ Q, Refines order p p)
variable (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

/-- Small set forcing preserves the strong, choiceless inaccessibility
criterion for maps from the full cumulative levels of the extension. -/
theorem small_preserves_inaccessible (δ : Ordinal V) (big : Iteration.Inaccessible δ.val)
    (small : Q ∈ cumulativeLevel δ.val) :
    letI := generic_extension_zf tr G re inQ top
    Iteration.Inaccessible (check tr G re one δ.val) := by
  letI := generic_extension_zf tr G re inQ top
  let j := checkEmbedding tr G re inQ top
  have reg := inaccessible_regular δ big
  have oneBelow : (1 : V) ∈ δ.val := δ.ordinal.toIsTransitive.transitive _ big.2.1 _ one_mem_ω
  have zero : (0 : V) ∈ δ.val := δ.ordinal.toIsTransitive.transitive _ big.2.1 _ empty_mem_ω
  have closed := regular_length_succ_closed δ oneBelow reg
  refine ⟨j.map_ordinal _ δ.ordinal,j.map_omega ▸ (j.mem_iff _ _).mpr big.2.1,?_⟩
  intro β hβ f ff
  obtain ⟨b,hb,rfl⟩ := (j.mem_image β δ.val).mp hβ
  let B := (δ.ordinal.of_mem hb).toOrdinal
  let S := rankNames Q b
  have low := rankNames_small δ closed reg small B hb
  have level := rankNames_value tr G re inQ top B
  obtain ⟨e,ef,onto⟩ := evaluation_graph tr G re inQ top S
  change _ = cumulativeLevel (j.toEmbedding b) at level
  change f ∈ j.toEmbedding δ.val ^ cumulativeLevel (j.toEmbedding b) at ff
  rw [← level] at ff
  have joined := compose_function ef ff
  have exactRange := compose_onto (mem_function_range_of_mem_function ff) onto rfl
  obtain ⟨g,gg,cap⟩ := generic_range_cover tr G re inQ top S δ zero _ joined
  obtain ⟨d,hd,bound⟩ := RankGround.bound_on_small big (product_in_limit δ closed low small) gg
  rw [exactRange] at cap
  exact ⟨j.toEmbedding d,(j.mem_iff _ _).mpr hd,subset_trans cap (j.map_subset bound)⟩

include inQ top in
/-- Every value of a fixed ordinal name below an inaccessible bound in
any small-forcing extension lies below a common smaller ground ordinal. -/
theorem small_forcing_bounds_ordinal_name (δ : Ordinal V) (big : Iteration.Inaccessible δ.val)
    (small : Q ∈ cumulativeLevel δ.val) (name : V) :
    ∃ b ∈ δ.val, ∀ H : GroundGeneric Q (Refines order),
      (genericNameModel tr H re).val name ∈ check tr H re one δ.val →
      (genericNameModel tr H re).val name ∈ check tr H re one b := by
  let test (p a : V) := a ∈ δ.val ∧ ForcesEqual Q order p (checkName one a) name
  have defined : ℒₛₑₜ-relation[V] test := by
    let args : Fin 3 → (Fin 2 → V) → V := ![fun v => checkName one (v 1),fun _ => name,fun v => v 0]
    have df : ∀ i, (ℒₛₑₜ).DefinableFunction (args i) := by
      intro i
      fin_cases i
      · exact DefinableFunction₁.comp (F := checkName one) (hF := checkName_definable one) (DefinableFunction.projection 1)
      · exact DefinableFunction.const name
      · exact DefinableFunction.projection 0
    exact (DefinableRel.comp (P := Membership.mem) (DefinableFunction.const δ.val) (DefinableFunction.projection 1)).and
      (Definable.substitution (force_rel Q order) (f := args) df)
  obtain ⟨F,dF,pick⟩ := definable_ordinal_selector test defined
  have values (p : V) : F p ∈ δ.val := by
    rcases pick p with yes | no
    · exact yes.2.1.1
    · exact no.2 ▸ δ.ordinal.toIsTransitive.transitive _ big.2.1 _ empty_mem_ω
  have fn := functionGraphOver_function Q δ.val F dF (fun p _ => values p)
  obtain ⟨b,hb,cap⟩ := RankGround.bound_on_small big small fn
  refine ⟨b,hb,fun H => ?_⟩
  letI := generic_extension_zf tr H re inQ top
  let j := checkEmbedding tr H re inQ top
  intro inδ
  obtain ⟨a,ha,eq⟩ := (j.mem_image _ δ.val).mp inδ
  obtain ⟨p,hp,forced⟩ := (nameSetoid_rel_iff tr H re (checkName one a) name).mp (Quotient.exact eq.symm)
  have selected := ((pick p).resolve_right fun no => no.1 ⟨a,δ.ordinal.of_mem ha,ha,forced⟩).2.1
  have same : check tr H re one (F p) = (genericNameModel tr H re).val name :=
    Quotient.sound ((nameSetoid_rel_iff tr H re (checkName one (F p)) name).mpr ⟨p,hp,selected.2⟩)
  have fp : F p ∈ b := cap _ (mem_range_of_kpair_mem
    ((functionGraphOver_apply Q F dF p _).mpr ⟨H.condition _ hp,rfl⟩))
  exact same ▸ (j.mem_iff _ _).mpr fp

end OpenTuring.SetTheory.Forcing
