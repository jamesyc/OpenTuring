module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.Berkeley.Movement

open OpenTuring.Logic.Membership
@[expose] public section


/-! The least ordinal supporting the restriction-stable critical-point
property is initial and has cofinally many possible critical points. -/

namespace OpenTuring.Theory.Berkeley

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem RestrictableEmbedding.restrict_critical {w D j M k : V}
    (h : RestrictableEmbedding w D j) (transD : IsTransitive D)
    (inside : M ∈ D) (transM : IsTransitive M) (fixed : OpenTuring.SetTheory.Arithmetic.At memRel j M M)
    (kIn : k ∈ M) (critical : IsCriticalPoint memRel j k) :
    ∃ r, RestrictableEmbedding w M r ∧ IsCriticalPoint memRel r k := by
  obtain ⟨r, rEmb, reads⟩ := h.restrict transD inside transM fixed
  refine ⟨r,rEmb,?_,?_⟩
  · intro x below
    have hx := transM.transitive k kIn x below
    exact (reads x x).mpr ⟨hx,hx,critical.1 x below⟩
  · obtain ⟨y,hy,_⟩ := rEmb.embedding.maps.1.1 k kIn
    refine ⟨y,hy,?_⟩
    obtain ⟨z,hz,ne⟩ := critical.2
    obtain ⟨_,_,unique⟩ := h.embedding.maps.1.1 k (transD.transitive M inside k kIn)
    have same := (unique y ((reads k y).mp hy).2.2).trans (unique z hz).symm
    exact fun eq => ne (eq.trans same)

private theorem criticalBelow_of_successor {w d eta : V} (property : CriticalBelow w d)
    (eq : d = succ eta) : CriticalBelow w eta := by
  intro M transM inside
  obtain ⟨D, transD, mIn, dIn, _, keeps⟩ := parameterEnvelope_three M d eta
  obtain ⟨j,k,below,emb,crit⟩ := property D transD dIn
  obtain ⟨fixedM,_,fixedEta⟩ := keeps emb.embedding
  have kEta : k ∈ eta := by
    rw [eq] at below
    rcases mem_succ_iff.mp below with same | strict
    · subst k
      obtain ⟨image, moves, ne⟩ := crit.2
      have etaD := transD.transitive M mIn eta inside
      obtain ⟨_,_,unique⟩ := emb.embedding.maps.1.1 eta etaD
      exact (ne ((unique eta fixedEta).trans (unique image moves).symm)).elim
    · exact strict
  obtain ⟨r,h,p⟩ := RestrictableEmbedding.restrict_critical emb transD mIn transM fixedM
    (transM.transitive eta inside k kEta) crit
  exact ⟨r,k,kEta,h,p⟩

private theorem least_critical_limit {w : V} {d : Ordinal V}
    (property : CriticalBelow w d.val)
    (least : ∀ eta : Ordinal V, CriticalBelow w eta.val → d ≤ eta) :
    ∀ eta ∈ d.val, succ eta ∈ d.val := by
  intro eta earlier
  letI := d.ordinal
  let first := (IsOrdinal.of_mem earlier).toOrdinal
  have bound : first.succ ≤ d := by
    intro x inside
    rcases mem_succ_iff.mp inside with rfl | before
    · exact earlier
    · exact d.ordinal.transitive eta earlier x before
  rcases lt_or_eq_of_le bound with below | equal
  · exact below
  · have exactSucc : d.val = succ eta := (congrArg Ordinal.val equal).symm
    exact (not_lt_of_ge (least first (criticalBelow_of_successor property exactSucc))
      (show first < d from earlier)).elim

theorem least_critical_cofinal {w : V} {d : Ordinal V}
    (property : CriticalBelow w d.val)
    (least : ∀ eta : Ordinal V, CriticalBelow w eta.val → d ≤ eta) :
    ∀ M : V, IsTransitive M → d.val ∈ M → ∀ eta ∈ d.val,
      ∃ j k, k ∈ d.val ∧ eta ∈ k ∧ RestrictableEmbedding w M j ∧ IsCriticalPoint memRel j k := by
  classical
  intro M transM dM eta etaBound
  by_contra failure
  letI := d.ordinal
  let etaOrd := (IsOrdinal.of_mem etaBound).toOrdinal
  let larger : Ordinal V := etaOrd.succ
  have largerD : larger < d := least_critical_limit property least eta etaBound
  have new : CriticalBelow w larger.val := by
    intro N transN largerN
    obtain ⟨D,transD,mIn,nIn,keeps⟩ := parameterEnvelope_pair M N
    have dIn := transD.transitive M mIn d.val dM
    obtain ⟨j,k,kBelow,emb,crit⟩ := property D transD dIn
    obtain ⟨fixedM,fixedN⟩ := keeps emb.embedding
    obtain ⟨smallM, embM, critM⟩ := RestrictableEmbedding.restrict_critical emb transD mIn
      transM fixedM (transM.transitive _ dM k kBelow) crit
    have smaller : k ∈ larger.val := by
      let kOrd := (IsOrdinal.of_mem kBelow).toOrdinal
      rcases lt_trichotomy kOrd etaOrd with below | same | higher
      · exact mem_succ_iff.mpr (.inr below)
      · exact mem_succ_iff.mpr (.inl (congrArg Ordinal.val same))
      · exact (failure ⟨smallM,k,kBelow,higher,embM,critM⟩).elim
    obtain ⟨smallN, embN, critN⟩ := RestrictableEmbedding.restrict_critical emb transD nIn
      transN fixedN (transN.transitive _ largerN k smaller) crit
    exact ⟨smallN,k,smaller,embN,critN⟩
  exact not_lt_of_ge (least larger new) largerD

private theorem cases_mem_succ_nat {n : V} (natural : n ∈ (ω : V)) :
    (0 : V) ∈ succ n ∧ ∀ i ∈ succ n, i = 0 ∨ ∃ j ∈ n, i = succ j := by
  apply naturalNumber_induction (fun n => (0 : V) ∈ succ n ∧ ∀ i ∈ succ n, i = 0 ∨ ∃ j ∈ n, i = succ j)
    (by definability) _ _ n natural
  · refine ⟨mem_succ_self _, fun i mem => ?_⟩
    simpa [mem_succ_iff, zero_def] using mem
  · intro n _ prev
    refine ⟨mem_succ_iff.mpr (.inr prev.1), fun i hi => ?_⟩
    rcases mem_succ_iff.mp hi with last | earlier
    · exact .inr ⟨n,mem_succ_self _,last⟩
    · rcases prev.2 i earlier with first | ⟨j,hj,eq⟩
      · exact .inl first
      · exact .inr ⟨j,mem_succ_iff.mpr (.inr hj),eq⟩

theorem critical_not_natural {w D j k : V} (transitive : IsTransitive D)
    (emb : CodedSelfEmbedding w D j) (kIn : k ∈ D)
    (crit : IsCriticalPoint memRel j k) : k ∉ (ω : V) := by
  intro natural
  let point : {x : V // x ∈ D} := ⟨k,kIn⟩
  obtain ⟨image, moved, different⟩ := crit.2
  apply different
  refine (show k = (emb.image point).val from ?_).trans ((emb.image_eq_iff point image).mpr moved)
  rcases (cases_mem_succ_nat natural).2 k (mem_succ_self k) with zero | ⟨p, before, successor⟩
  · have empty : k = ∅ := zero.trans zero_def
    exact empty.trans ((emb.preserves_empty transitive point).mp empty).symm
  · let pred : {x : V // x ∈ D} := ⟨p,transitive.transitive _ kIn _ before⟩
    have fixed := (emb.image_eq_iff pred p).mpr (crit.1 p before)
    have after := (emb.preserves_successor transitive pred point).mp successor
    rw [fixed] at after
    exact successor.trans after.symm

theorem criticalBelow_uncountable {w : V} {d : Ordinal V}
    (property : CriticalBelow w d.val) : (ω : V) ∈ d.val := by
  let D := TransitiveClosure.transClosure ({d.val} : V)
  have transitive : IsTransitive D := inferInstance
  have inside : d.val ∈ D := TransitiveClosure.self_subset_transClosure d.val (by simp)
  obtain ⟨j,k,earlier,emb,crit⟩ := property D transitive inside
  letI := d.ordinal
  let kOrd := (IsOrdinal.of_mem earlier).toOrdinal
  let natOrd := (IsOrdinal.ω (V := V)).toOrdinal
  rcases lt_trichotomy natOrd kOrd with below | same | above
  · exact d.ordinal.transitive k earlier _ below
  · rw [show (ω : V) = k from congrArg Ordinal.val same]
    exact earlier
  · exact (critical_not_natural transitive emb.embedding
      (transitive.transitive _ inside k earlier) crit above).elim

private theorem criticalBelow_of_bijection {w delta eta f : V}
    (ordinal : IsOrdinal delta) (property : CriticalBelow w delta)
    (earlier : eta ∈ delta) (bijection : IsBijection memRel f eta delta) : CriticalBelow w eta := by
  classical
  let etaOrd := (IsOrdinal.of_mem earlier).toOrdinal
  intro M transM etaM
  obtain ⟨D,transD,mIn,fIn,dIn,keeps⟩ := parameterEnvelope_three M f delta
  obtain ⟨j,k,kBelow,emb,crit⟩ := property D transD dIn
  obtain ⟨fixedM,fixedF,_⟩ := keeps emb.embedding
  have smaller : k ∈ eta := by
    by_contra tooLarge
    let kOrd := (IsOrdinal.of_mem kBelow).toOrdinal
    have lower : etaOrd ≤ kOrd := le_of_not_gt (fun h : kOrd < etaOrd => tooLarge h)
    obtain ⟨x,xIn,reads⟩ := bijection.2.1 k kBelow
    have xK := lower x xIn
    have raw := (Arithmetic.at_iff f x k).mp reads
    have pairD := transD.transitive f fIn _ raw
    have xD := (OpenTuring.SetTheory.Graphs.pair_components_in transD pairD).1
    let src : {v : V // v ∈ D} := ⟨x,xD⟩
    let dst : {v : V // v ∈ D} := ⟨k,transD.transitive delta dIn k kBelow⟩
    let table : {v : V // v ∈ D} := ⟨f,fIn⟩
    let pair : {v : V // v ∈ D} := ⟨⟨x,k⟩ₖ,pairD⟩
    have saved := (emb.embedding.preserves_mem pair table).mp raw
    rw [(emb.embedding.image_eq_iff table f).mpr fixedF,
      (emb.embedding.preserves_kpair transD src dst pair).mp rfl,
      (emb.embedding.image_eq_iff src x).mpr (crit.1 x xK)] at saved
    obtain ⟨_,_,unique⟩ := bijection.1.1.1 x xIn
    have same := (unique _ ((Arithmetic.at_iff f _ _).mpr saved)).trans (unique k reads).symm
    obtain ⟨image, moved, ne⟩ := crit.2
    exact ne (same.symm.trans ((emb.embedding.image_eq_iff dst image).mpr moved))
  obtain ⟨r,h,p⟩ := RestrictableEmbedding.restrict_critical emb transD mIn transM fixedM
    (transM.transitive eta etaM k smaller) crit
  exact ⟨r,k,smaller,h,p⟩

theorem least_critical_initial {w : V} {d : Ordinal V} (property : CriticalBelow w d.val)
    (least : ∀ eta : Ordinal V, CriticalBelow w eta.val → d ≤ eta) :
    IsInitialOrdinal memRel d.val := by
  letI := d.ordinal
  refine ⟨⟨d.ordinal.transitive,fun eta inside => (IsOrdinal.of_mem inside).transitive⟩,?_⟩
  intro eta inside f bijection
  let etaOrd := (IsOrdinal.of_mem inside).toOrdinal
  have smaller := criticalBelow_of_bijection d.ordinal property inside bijection
  exact not_lt_of_ge (least etaOrd smaller) (show etaOrd < d from inside)

theorem berkeley_of_restrictable_movement
    (movement : HasRestrictableMovingSet (ω : V)) : ∃ delta, IsBerkeley memRel (ω : V) delta := by
  obtain ⟨bound,existsBound⟩ := movement.ordinal_bound
  obtain ⟨d,property,least⟩ :=
    exists_minimal (CriticalBelow (ω : V)) (criticalBelow_definable (ω : V)) ⟨bound,existsBound⟩
  have omegaModel := (Arithmetic.omega_iff (ω : V)).mpr rfl
  refine ⟨d.val,omegaModel,least_critical_initial property least,?_ ,?_⟩
  · exact d.ordinal.transitive _ (criticalBelow_uncountable property)
  · intro M props eta earlier
    obtain ⟨j,k,below,above,emb,crit⟩ := least_critical_cofinal property least M
      ((transitive_semantics M).mp props.1) props.2 eta earlier
    exact ⟨j,k,below,above,emb.embedding.maps,emb.embedding.elementary,crit⟩

theorem berkeleyAxiom_of_restrictable_movement (movement : HasRestrictableMovingSet (ω : V))
    (env : Nat → V) : eval memRel berkeleyAxiom env := by
  obtain ⟨delta,cardinal⟩ := berkeley_of_restrictable_movement movement
  exact eval_berkeleyAxiom.mpr ⟨ω,delta,cardinal⟩

end OpenTuring.Theory.Berkeley
