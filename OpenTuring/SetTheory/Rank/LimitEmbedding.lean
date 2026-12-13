module
public import OpenTuring.SetTheory.Rank.LimitElementarity
public import OpenTuring.Logic.SatisfactionSemantics

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SquareRepresentation.NamedModel

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder SetContextWithChoice

variable {A : Type u} {V : Type v} {M : Algebra A} (N : NamedModel M V)

theorem rank_to_internal {a stage : V} (rank : N.Rank a stage) : Internal.RankLike N.mem a stage := by
  obtain ⟨ordinal, graph, info, value⟩ := rank
  exact ⟨⟨ordinal.transitive, ordinal.members_transitive⟩, N.succ a, graph, N.mem_succ a,
    info.internal N.toSquareContext, value⟩

theorem limit_graph {w heights stages limit : V} (run : N.CriticalRun w heights stages)
    (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w)
    (covers : ∀ x, N.mem x limit ↔ ∃ n stage, OpenTuring.SetTheory.Arithmetic.At N.mem stages n stage ∧ N.mem x stage) :
    ∃ graph, Internal.FunctionInto N.mem graph limit limit ∧
      ∀ x y, OpenTuring.SetTheory.Arithmetic.At N.mem graph x y ↔ N.mem x limit ∧ N.square.rel (M.constant .J) x y := by
  have active (x : V) (hx : N.mem x limit) : N.square.activePoint x := by
    obtain ⟨i,s,atS,hs⟩ := (covers x).mp hx
    exact active_transitive N.laws (run.stageSequence.active i s atS) hs
  have reachable (x : V) (hx : N.mem x limit) :
      ∃ y, N.square.rel (M.constant .J) x y :=
    j_has_image N.laws ⟨x, active x hx⟩
  have defn := Definable.atom (S := N.square) (n := 2) (M.constant .J)
    (i := 0) (j := 1) (by decide) (by decide)
  obtain ⟨graph, function, values⟩ := N.functionOf [] defn
    (fun _ _ _ ha hb => j_single_valued N.laws N.active_closure ha hb) limit reachable
  refine ⟨graph, ⟨function, fun x hx y hy => ?_⟩, values⟩
  have edge := ((values x y).mp hy).2
  obtain ⟨i,stage,atStage,member⟩ := (covers x).mp hx
  have iIn := SetRecursion.at_domain run.stageSequence.functionOn atStage
  obtain ⟨next,atNext,_⟩ := run.stageSequence.functionOn.1 (N.succ i) (N.omega_succ omega iIn)
  let s : N.Active := ⟨stage, run.stageSequence.active i stage atStage⟩
  let t : N.Active := ⟨next, run.stageSequence.active (N.succ i) next atNext⟩
  let p : N.Active := ⟨x,active x hx⟩
  have stageImage := run.stageSequence.image (a := s) (b := t) iIn atStage atNext
  have fact := (N.preserves_membership p s).mp member
  rw [stageImage] at fact
  have value : (N.embedding p).val = y := j_single_valued N.laws N.active_closure (N.embedding_edge p) edge
  exact (covers y).mpr ⟨N.succ i,next,atNext,value ▸ fact⟩

theorem limit_embedding_elementary {w heights stages limit f : V}
    (run : N.CriticalRun w heights stages) (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w)
    (activeW : N.square.activePoint w)
    (covers : ∀ x, N.mem x limit ↔ ∃ n stage, OpenTuring.SetTheory.Arithmetic.At N.mem stages n stage ∧ N.mem x stage)
    (graph : ∀ x y, OpenTuring.SetTheory.Arithmetic.At N.mem f x y ↔ N.mem x limit ∧ N.square.rel (M.constant .J) x y) :
    Internal.InternallyElementaryOn N.mem w limit f := by
  intro arity count rows code
  obtain ⟨_,sat,_,_,table⟩ := N.truthSet_exists omega code limit
  refine ⟨sat,table,fun i hi source target typedSource typedTarget mapped => ?_⟩
  obtain ⟨n, earlier, hEarlier, sourceIn⟩ := run.bound_assignment omega
    (fun _ hx => (covers _).mp hx) arity code.1 source typedSource
  have nIn := SetRecursion.at_domain run.stageSequence.functionOn hEarlier
  obtain ⟨later,hLater,_⟩ := run.stageSequence.functionOn.1 (N.succ n) (N.omega_succ omega nIn)
  let a : N.Active := ⟨arity,active_transitive N.laws activeW code.1⟩
  let c : N.Active := ⟨count,active_transitive N.laws activeW code.2.1⟩
  let r : N.Active := ⟨rows,N.syntax_active omega activeW code⟩
  let ix : N.Active := ⟨i,active_transitive N.laws c.property hi⟩
  let s : N.Active := ⟨earlier, run.stageSequence.active n earlier hEarlier⟩
  let t : N.Active := ⟨later, run.stageSequence.active (N.succ n) later hLater⟩
  let env : N.Active := ⟨source,N.assignment_active sourceIn a.property s.property⟩
  have jS := run.stageSequence.image (a := s) (b := t) nIn hEarlier hLater
  have fixA := N.fixes_natural omega activeW a code.1
  have newType := (N.preserves_functionInto env a s).mp sourceIn
  rw [jS,fixA] at newType
  have supports (j x : V) (hj : N.mem j arity) (atSource : OpenTuring.SetTheory.Arithmetic.At N.mem source j x) :
      ∃ y, OpenTuring.SetTheory.Arithmetic.At N.mem (N.embedding env).val j y ∧ OpenTuring.SetTheory.Arithmetic.At N.mem target j y := by
    let index : N.Active := ⟨j,active_transitive N.laws a.property hj⟩
    let v : N.Active := ⟨x,active_transitive N.laws s.property (sourceIn.2 j hj x atSource)⟩
    have fixIndex := N.fixes_natural omega activeW index ((N.omega_ordinal omega).transitive arity code.1 j hj)
    have act := (N.preserves_at env index v).mp atSource
    rw [fixIndex] at act
    have member : N.mem x limit := typedSource.2 j hj x atSource
    have value := (graph x (N.embedding v).val).mpr ⟨member,N.embedding_edge v⟩
    exact ⟨(N.embedding v).val,act,mapped j hj x _ atSource value⟩
  have sameTarget : (N.embedding env).val = target := by
    apply N.function_ext newType.1 typedTarget.1
    intro j v hj
    obtain ⟨x, atX, _⟩ := typedSource.1.1 j hj
    obtain ⟨y, new, provided⟩ := supports j x hj atX
    obtain ⟨_,_,one⟩ := newType.1.1 j hj
    obtain ⟨_,_,other⟩ := typedTarget.1.1 j hj
    exact ⟨fun hv => ((one y new).trans (one v hv).symm) ▸ provided,
      fun hv => ((other y provided).trans (other v hv).symm) ▸ new⟩
  have targetIn : Internal.FunctionInto N.mem target arity later := sameTarget ▸ newType
  have sourceElementary := run.elementary_limit omega covers n earlier hEarlier
  have targetElementary := run.elementary_limit omega covers (N.succ n) later hLater
  have transported := N.preserves_satisfiesAt omega activeW a c r s ix env code hi sourceIn
  rw [jS, sameTarget] at transported
  exact (N.satisfiesAt_iff_table omega code table hi typedSource).symm.trans
    ((sourceElementary.2 _ _ _ code i hi source sourceIn).symm.trans
      (transported.trans ((targetElementary.2 _ _ _ code i hi target targetIn).trans
        (N.satisfiesAt_iff_table omega code table hi typedTarget))))

end OpenTuring.SquareRepresentation.NamedModel
