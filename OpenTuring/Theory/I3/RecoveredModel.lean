module
public import OpenTuring.SetTheory.Rank.LimitEmbedding
public import OpenTuring.Theory.I3.Witness
public import OpenTuring.Theory.ZF.Adapters.RecoveredZFC
public import OpenTuring.SetTheory.Embeddings.CriticalPoint

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.SquareRepresentation.NamedModel

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder SetContextWithChoice

variable {A V : Type} {M : Algebra A} (N : NamedModel M V)

noncomputable def classGraphEmbedding :
    OpenTuring.SetTheory.Embeddings.ClassGraphEmbedding N.mem N.mem N.square.activePoint N.square.activePoint
      (N.square.rel (M.constant .J)) :=
  OpenTuring.SetTheory.Embeddings.ClassGraphEmbedding.ofTotalEnvironment N.embedding
    (by
      intro x y
      constructor
      · intro edge
        have active := (j_active N.laws N.active_closure edge).1
        exact ⟨active, j_single_valued N.laws N.active_closure (N.embedding_edge ⟨x, active⟩) edge⟩
      · rintro ⟨active, rfl⟩
        exact N.embedding_edge ⟨x, active⟩)
    (by obtain ⟨w, active, _⟩ := N.active_omega_exists; exact ⟨⟨w, active⟩⟩)
    (fun p n bound env => local_elementarity N.laws N.active_closure p n bound env)

theorem Critical.isCriticalPoint {point stage : N.Active} (critical : N.Critical point stage) :
    N.classGraphEmbedding.IsCriticalPoint point := by
  refine ⟨(N.rank_to_internal critical.rank).1, ?_, fun x member =>
    congrArg Subtype.val (critical.fixedBelow x ?_)⟩
  · intro fixed
    have moved := critical.movesUp
    change N.mem point.val (N.embedding point).val at moved
    change (N.embedding point).val = point.val at fixed
    exact critical.rank.1.not_mem_self (fixed ▸ moved)
  · exact N.rank_contains_ordinal critical.rank x.val member

/-- The limit of the internally coded critical sequence carries a nonidentity
set-coded elementary embedding. -/
theorem recovered_witness : ∃ w height stage graph, OpenTuring.Theory.I3.Witness N.mem w height stage graph := by
  obtain ⟨w,active,omega⟩ := N.active_omega_exists
  obtain ⟨point,stage,crit⟩ := N.critical_exists
  obtain ⟨heights,stages,run,h0,s0⟩ := N.critical_run omega active crit
  obtain ⟨limit,rank,below,covers⟩ := run.limitRank omega
  obtain ⟨graph,into,values⟩ := N.limit_graph run omega covers
  have pointIn := N.rank_contains_ordinal rank point.val (below N.empty point.val h0)
  have edge := (values point.val (N.embedding point).val).mpr ⟨pointIn,N.embedding_edge point⟩
  have otherIn := into.2 point.val pointIn (N.embedding point).val edge
  have different : point.val ≠ (N.embedding point).val := by
    intro eq
    have moved : N.mem point.val (N.embedding point).val := crit.movesUp
    exact crit.rank.1.not_mem_self (by simpa only [← eq] using moved)
  exact ⟨w, N.operations.unionSet.union (N.range heights), limit, graph,
    ⟨omega, N.rank_to_internal rank, run.limit_inductive omega rank below, into,
      ⟨point.val, (N.embedding point).val, pointIn, otherIn, edge, different⟩,
      N.limit_embedding_elementary run omega active covers values⟩⟩

theorem recovered_i3 : Internal.HasI3 N.mem :=
  OpenTuring.Theory.I3.hasI3_iff_witness.mpr N.recovered_witness

theorem recovered_model : ZFCI3Model N.mem :=
  (Theory.assignmentValid_adjoin_iff _ _ N.mem).mpr
    ⟨N.recovered_zfc, fun _ => UncheckedSetFormula.holds_i3.mpr N.recovered_i3⟩

end OpenTuring.SquareRepresentation.NamedModel

namespace OpenTuring.Calculus.RelationEquations

theorem consistency_of_equational_underivability
    (h : ¬Derives Manifest.final (.const .D) (.const .J)) : OpenTuring.Theory.I3.ZFCI3Consistent := by
  obtain ⟨_, _, _, ⟨N⟩⟩ := OpenTuring.SquareRepresentation.namedModel_of_underivability h
  exact OpenTuring.Logic.Membership.Theory.consistent_of_model N.mem ZFCI3Axiom N.operations.inhabited N.recovered_model

end OpenTuring.Calculus.RelationEquations
