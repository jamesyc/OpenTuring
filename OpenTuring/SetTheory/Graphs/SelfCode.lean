module
public import OpenTuring.SetTheory.Graphs.GoodImages
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

open OpenTuring.Graph (TotalStrongMultimap)

/-! Self-coded graph movement is equivalent to movement by set-coded strong
multimaps. The construction retains all good images using Separation. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph.SelfCode

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem decoded_definable (G H : V) :
    ℒₛₑₜ-relation (Decoded (fun x y : V => x ∈ y) G H) := by
  unfold Decoded
  definability

/-- The outer pair used by the literal incidence decoder. -/
noncomputable def edgeCode (U E : V) : V :=
  repl (fun p => ({kpair.π₁ p, {kpair.π₂ p, U}} : V)) (by definability) E

/-- The edge-code set is also part of the carrier, as required by the
selected four-variable source sentence. -/
noncomputable def carrier (U E : V) : V := U ∪ edgeCode U E

theorem mem_edgeCode_iff {K U E p : V} (hE : E ⊆ K ×ˢ K) :
    p ∈ edgeCode U E ↔
      ∃ x ∈ K, ∃ y ∈ K, ⟨x,y⟩ₖ ∈ E ∧ p = ({x,{y,U}} : V) := by
  change (p ∈ repl (fun q => ({kpair.π₁ q, {kpair.π₂ q,U}} : V)) _ E) ↔ _
  rw [repl_spec]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hE q hq)
    exact ⟨x, hx, y, hy, hq, by simp⟩
  · rintro ⟨x, hx, y, hy, he, rfl⟩
    exact ⟨⟨x,y⟩ₖ, he, by simp⟩

private theorem marker_not_mem_code {K U E : V} (hE : E ⊆ K ×ˢ K)
    (_hKU : K ⊆ U) (transitive : IsTransitive U) : U ∉ edgeCode U E := by
  intro h
  obtain ⟨x, hx, y, hy, he, eq⟩ := (mem_edgeCode_iff hE).mp h
  have tagIn : ({y,U} : V) ∈ U :=
    (congrArg (fun w : V => ({y,U} : V) ∈ w) eq).mpr (by simp)
  exact mem_irrefl U (transitive.transitive _ tagIn U (by simp))

theorem marker_not_mem_carrier {K U E : V} (hE : E ⊆ K ×ˢ K)
    (hKU : K ⊆ U) (transitive : IsTransitive U) : U ∉ carrier U E := by
  intro h
  rcases mem_union_iff.mp h with h | h
  · exact mem_irrefl U h
  · exact marker_not_mem_code hE hKU transitive h

theorem tag_not_mem_carrier {K U E : V} (hE : E ⊆ K ×ˢ K)
    (hKU : K ⊆ U) (transitive : IsTransitive U) (y : V) :
    ({y,U} : V) ∉ carrier U E := by
  intro h
  rcases mem_union_iff.mp h with h | h
  · exact mem_irrefl U (transitive.transitive _ h U (by simp))
  · obtain ⟨x, hx, z, hz, he, eq⟩ := (mem_edgeCode_iff hE).mp h
    have Uin : U ∈ ({x,{z,U}} : V) := by rw [← eq]; simp
    rcases (show U = x ∨ U = ({z,U} : V) by simpa using Uin) with same | same
    · exact mem_irrefl U (same.symm ▸ hKU x hx)
    · exact mem_irrefl U ((congrArg (fun w : V => U ∈ w) same).mpr (by simp))

theorem original_mem_carrier {K U E x : V} (hKU : K ⊆ U) (hx : x ∈ K) :
    x ∈ carrier U E := mem_union_iff.mpr (.inl (hKU x hx))

/-- On the enlarged carrier, the literal decoder has exactly the original
edge relation.  Every additional carrier element is isolated. -/
theorem decoded_self_iff {K U E x y : V} (hE : E ⊆ K ×ˢ K)
    (hKU : K ⊆ U) (transitive : IsTransitive U)
    (hx : x ∈ carrier U E) (hy : y ∈ carrier U E) :
    Decoded (fun a b : V => a ∈ b) (carrier U E) (carrier U E) x y ↔
      ⟨x,y⟩ₖ ∈ E := by
  constructor
  · rintro ⟨p, t, hp, hxp, htp, hyt, ht⟩
    rcases mem_union_iff.mp hp with hpU | hpC
    · exact (ht (mem_union_iff.mpr (.inl (transitive.transitive p hpU t htp)))).elim
    · obtain ⟨s, hs, v, hv, hsv, hp⟩ := (mem_edgeCode_iff hE).mp hpC
      subst p
      have xs : x = s := by
        rcases (show x = s ∨ x = ({v,U} : V) by simpa using hxp) with eq | eq
        · exact eq
        · exact (tag_not_mem_carrier hE hKU transitive v (eq ▸ hx)).elim
      have tt : t = ({v,U} : V) := by
        rcases (show t = s ∨ t = ({v,U} : V) by simpa using htp) with eq | eq
        · exact (ht (eq.symm ▸ original_mem_carrier hKU hs)).elim
        · exact eq
      have yv : y = v := by
        rw [tt] at hyt
        rcases (show y = v ∨ y = U by simpa using hyt) with eq | eq
        · exact eq
        · exact (marker_not_mem_carrier hE hKU transitive (eq ▸ hy)).elim
      simpa [xs, yv] using hsv
  · intro hxy
    have xyK := kpair_mem_iff.mp (hE _ hxy)
    refine ⟨{x,{y,U}}, {y,U}, ?_, by simp, by simp, by simp,
      tag_not_mem_carrier hE hKU transitive y⟩
    exact mem_union_iff.mpr (.inr ((mem_edgeCode_iff hE).mpr
      ⟨x, xyK.1, y, xyK.2, hxy, rfl⟩))

/-- The ordinary set-coded graph movement property, restricted to graphs
whose vertices have outgoing edges.  The supplied mathematical argument uses
a truth-label graph with this property; that graph construction is formalized separately in `RelationalMovement`. -/
def NonisolatedMultimapMovement : Prop :=
  ∃ a : V, ∀ K E : V, a ⊆ K → E ⊆ K ×ˢ K →
    (∀ x ∈ K, ∃ y ∈ K, ⟨x,y⟩ₖ ∈ E) →
    ∃ R : V,
      TotalStrongMultimap (fun x => x ∈ K)
        (fun x y => ⟨x,y⟩ₖ ∈ E) (fun x u => ⟨x,u⟩ₖ ∈ R) ∧
      ∃ z ∈ a, ⟨z,z⟩ₖ ∉ R

/-- A formulation using actual set-coded relations, before converting them
to the short incidence decoder.  The edge relation is still the exact
self-decoded relation on each arbitrary set `G`. -/
def SelfGraphMovement : Prop :=
  ∃ a : V, ∀ G : V, ∃ R : V, R ⊆ G ×ˢ G ∧
    TotalStrongMultimap (fun x => x ∈ G)
      (Decoded (fun x y : V => x ∈ y) G G) (fun x u => ⟨x,u⟩ₖ ∈ R) ∧
    ∃ z ∈ a, ⟨z,z⟩ₖ ∉ R

set_option maxHeartbeats 2000000 in
theorem graphSentence_has_selfGraphMovement
    (sentence : GraphSentenceMeaning (fun x y : V => x ∈ y)) :
    SelfGraphMovement (V := V) := by
  obtain ⟨a, ha⟩ := sentence
  refine ⟨a, fun G => ?_⟩
  obtain ⟨H, good, z, hza, missing⟩ := ha G
  let edge : V → V → Prop := Decoded (fun x y : V => x ∈ y) G G
  let candidate : V → V → Prop := Decoded (fun x y : V => x ∈ y) G H
  let P : V → Prop := fun p =>
    GoodImage (fun x => x ∈ G) edge candidate (kpair.π₁ p) (kpair.π₂ p)
  have hP : ℒₛₑₜ-predicate P := by
    have edges : ℒₛₑₜ-relation edge := decoded_definable G G
    have candidates : ℒₛₑₜ-relation candidate := decoded_definable G H
    unfold P GoodImage
    definability
  let R := sep (G ×ˢ G) P hP
  have member (x u : V) :
      ⟨x,u⟩ₖ ∈ R ↔ x ∈ G ∧ GoodImage (fun x => x ∈ G) edge candidate x u := by
    simp only [R, mem_sep_iff, kpair_mem_iff, P, kpair.π₁_kpair, kpair.π₂_kpair]
    constructor
    · rintro ⟨⟨hx, hu⟩, hg⟩
      exact ⟨hx, hg⟩
    · rintro ⟨hx, hg⟩
      exact ⟨⟨hx, hg.1⟩, hg⟩
  refine ⟨R, fun p hp => (mem_sep_iff.mp hp).1, ⟨?_, ?_, ?_⟩, z, hza, ?_⟩
  · intro x u hxu
    exact ⟨((member x u).mp hxu).1, ((member x u).mp hxu).2.1⟩
  · intro x hx
    obtain ⟨u, hu⟩ := good x hx
    exact ⟨u, (member x u).mpr ⟨hx, hu⟩⟩
  · intro x y u v hxy hxu hyv
    have first := ((member x u).mp hxu).2
    have second := ((member y v).mp hyv).2
    exact first.2.2 v second.1 y second.2.1 hxy
  · intro hzz
    exact missing ((member z z).mp hzz).2.2.1

/-- Restrict the already constructed set-coded multimap to the original
nonisolated graph. Intersection supplies the restriction; no second
Separation or choice of representatives is needed. -/
theorem graphSentence_has_setMultimap
    (sentence : GraphSentenceMeaning (fun x y : V => x ∈ y)) :
    NonisolatedMultimapMovement (V := V) := by
  obtain ⟨a, ha⟩ := graphSentence_has_selfGraphMovement sentence
  refine ⟨a, fun K E haK hE outgoing => ?_⟩
  let U := TransitiveClosure.transClosure K
  have transitive : IsTransitive U := inferInstance
  have hKU : K ⊆ U := TransitiveClosure.self_subset_transClosure
  let G := carrier U E
  have hKG (x : V) (hx : x ∈ K) : x ∈ G := original_mem_carrier hKU hx
  have decode (x y : V) (hx : x ∈ G) (hy : y ∈ G) :=
    decoded_self_iff hE hKU transitive hx hy
  obtain ⟨R, _, hmap, z, hza, missing⟩ := ha G
  have outgoing' : ∀ x, x ∈ K → ∃ y, y ∈ K ∧ Decoded (fun a b : V => a ∈ b) G G x y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := outgoing x hx
    exact ⟨y, hy, (decode x y (hKG x hx) (hKG y hy)).mpr hxy⟩
  have supported : ∀ x y, x ∈ G → y ∈ G →
      Decoded (fun a b : V => a ∈ b) G G x y → x ∈ K ∧ y ∈ K := by
    intro x y hx hy hxy
    exact kpair_mem_iff.mp (hE _ ((decode x y hx hy).mp hxy))
  have member (x u : V) :
      ⟨x,u⟩ₖ ∈ (K ×ˢ K) ∩ R ↔ x ∈ K ∧ u ∈ K ∧ ⟨x,u⟩ₖ ∈ R := by
    simp only [mem_inter_iff, kpair_mem_iff, and_assoc]
  refine ⟨(K ×ˢ K) ∩ R, ⟨?_, ?_, ?_⟩, z, hza, ?_⟩
  · intro x u hxu
    exact ⟨((member x u).mp hxu).1, ((member x u).mp hxu).2.1⟩
  · intro x hx
    obtain ⟨u, hxu⟩ := hmap.total x (hKG x hx)
    exact ⟨u, (member x u).mpr
      ⟨hx, nonisolated_closed hmap hKG outgoing' supported hx hxu, hxu⟩⟩
  · intro x y u v hxy hxu hyv
    obtain ⟨hx, hu, hxu⟩ := (member x u).mp hxu
    obtain ⟨hy, hv, hyv⟩ := (member y v).mp hyv
    exact (decode u v (hKG u hu) (hKG v hv)).mp
      (hmap.preserves ((decode x y (hKG x hx) (hKG y hy)).mpr hxy) hxu hyv)
  · exact fun hzz => missing ((member z z).mp hzz).2.2

private theorem tag_not_mem_transitive {U : V} (transitive : IsTransitive U) (y : V) :
    ({y,U} : V) ∉ U := by
  intro h
  exact mem_irrefl U (transitive.transitive _ h U (by simp))

/-- Incidence coding is exact on a transitive set containing the genuine
carrier.  Unlike the self-code lemma, the relation code is not added to `G`.
Both arguments may range over the larger transitive set. -/
theorem decoded_edgeCode_iff {G U R x y : V} (hR : R ⊆ G ×ˢ G)
    (hGU : G ⊆ U) (transitive : IsTransitive U) (hx : x ∈ U) (hy : y ∈ U) :
    Decoded (fun a b : V => a ∈ b) G (edgeCode U R) x y ↔ ⟨x,y⟩ₖ ∈ R := by
  constructor
  · rintro ⟨p, t, hp, hxp, htp, hyt, ht⟩
    obtain ⟨s, hs, v, hv, hsv, hp⟩ := (mem_edgeCode_iff hR).mp hp
    subst p
    have xs : x = s := by
      rcases (show x = s ∨ x = ({v,U} : V) by simpa using hxp) with eq | eq
      · exact eq
      · exact (tag_not_mem_transitive transitive v (eq ▸ hx)).elim
    have tt : t = ({v,U} : V) := by
      rcases (show t = s ∨ t = ({v,U} : V) by simpa using htp) with eq | eq
      · exact (ht (eq.symm ▸ hs)).elim
      · exact eq
    have yv : y = v := by
      rw [tt] at hyt
      rcases (show y = v ∨ y = U by simpa using hyt) with eq | eq
      · exact eq
      · exact (mem_irrefl U (eq ▸ hy)).elim
    simpa [xs, yv] using hsv
  · intro hxy
    have xyG := kpair_mem_iff.mp (hR _ hxy)
    refine ⟨{x,{y,U}}, {y,U}, (mem_edgeCode_iff hR).mpr
      ⟨x, xyG.1, y, xyG.2, hxy, rfl⟩, by simp, by simp, by simp, ?_⟩
    intro tagIn
    exact tag_not_mem_transitive transitive y (hGU _ tagIn)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- The unbounded other input of the literal source lies in every transitive
set containing the edge-code carrier whenever the edge antecedent holds. -/
theorem decoded_endpoint_mem {G U x y : V} (hGU : G ⊆ U)
    (transitive : IsTransitive U)
    (edge : Decoded (fun a b : V => a ∈ b) G G x y) : y ∈ U := by
  obtain ⟨p, t, hp, hxp, htp, hyt, ht⟩ := edge
  exact transitive.transitive t (transitive.transitive p (hGU p hp) t htp) y hyt

theorem selfGraphMovement_has_graphSentence (movement : SelfGraphMovement (V := V)) :
    GraphSentenceMeaning (fun x y : V => x ∈ y) := by
  obtain ⟨a, ha⟩ := movement
  refine ⟨a, fun G => ?_⟩
  obtain ⟨R, hR, hmap, z, hza, missing⟩ := ha G
  let U := TransitiveClosure.transClosure (a ∪ G)
  have transitive : IsTransitive U := inferInstance
  have hAU (x : V) (hx : x ∈ a) : x ∈ U :=
    TransitiveClosure.self_subset_transClosure x (mem_union_iff.mpr (.inl hx))
  have hGU (x : V) (hx : x ∈ G) : x ∈ U :=
    TransitiveClosure.self_subset_transClosure x (mem_union_iff.mpr (.inr hx))
  have decode (x y : V) (hx : x ∈ U) (hy : y ∈ U) :=
    decoded_edgeCode_iff hR hGU transitive hx hy
  refine ⟨edgeCode U R, ?_, z, hza, ?_⟩
  · intro x hx
    obtain ⟨u, hxu⟩ := hmap.total x hx
    have hu : u ∈ G := (hmap.supported hxu).2
    refine ⟨u, hu, (decode x u (hGU x hx) (hGU u hu)).mpr hxu, ?_⟩
    intro v hv y hyv hxy
    have hyU : y ∈ U := decoded_endpoint_mem hGU transitive hxy
    have relation : ⟨y,v⟩ₖ ∈ R := (decode y v hyU (hGU v hv)).mp hyv
    exact hmap.preserves hxy hxu relation
  · intro hzz
    exact missing ((decode z z (hAU z hza) (hAU z hza)).mp hzz)

/-- Equivalence between graph movement and set-coded strong multimaps of self-decoded graphs. -/
theorem graphSentence_iff_selfGraphMovement :
    GraphSentenceMeaning (fun x y : V => x ∈ y) ↔ SelfGraphMovement (V := V) :=
  ⟨graphSentence_has_selfGraphMovement, selfGraphMovement_has_graphSentence⟩

end OpenTuring.SetTheory.Graph.SelfCode
