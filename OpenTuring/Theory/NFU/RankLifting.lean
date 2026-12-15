module
public import OpenTuring.Theory.NFU.GraphRanks
public import OpenTuring.Theory.NFU.GraphCollections

/-! The mixed-type lifting statement underlying rank initiality. Its ambient
induction predicate is stratified: proposed target objects lie six types above
their prospective preimages. Fixedness is used only on a supplied represented
transitive collection, never as a comprehension predicate. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def GraphRankLift (v : V) : Prop :=
  ∀z, model.IsGraphType z → model.GraphRankLe z (model.graphRaise v) →
    ∃y, model.IsGraphType y ∧ model.GraphRankLe y v ∧ model.graphRaise y = z

theorem graphRankLift_defined : Definable E (fun _ : Fin 1 => 0)
    (fun args => model.GraphRankLift (args 0)) := by
  let witnessTypes : Fin 3 → Int := Fin.cases 0 (Fin.cases 6 (fun _ => 0))
  have witnessType : Definable E witnessTypes (fun args => model.IsGraphType (args 0)) :=
    model.isGraphType_defined _ 0
  have witnessRank : Definable E witnessTypes (fun args => model.GraphRankLe (args 0) (args 2)) :=
    model.graphRankLe_defined 0 2 rfl
  have witnessRaise : Definable E witnessTypes (fun args => model.graphRaise (args 0) = args 1) :=
    model.graphRaise_defined 0 1 rfl
  have witness := (witnessType.and (witnessRank.and witnessRaise)).ex_first
  let targetTypes : Fin 3 → Int := Fin.cases 6 (Fin.cases 6 (fun _ => 0))
  have targetRaise : Definable E targetTypes (fun args => model.graphRaise (args 2) = args 0) :=
    model.graphRaise_defined 2 0 rfl
  have targetRank : Definable E targetTypes (fun args => model.GraphRankLe (args 1) (args 0)) :=
    model.graphRankLe_defined 1 0 rfl
  have bound : Definable E (Fin.cases 6 (fun _ : Fin 1 => 0))
      (fun args => model.GraphRankLe (args 0) (model.graphRaise (args 1))) :=
    targetRaise.substitute (f := fun args => model.graphRaise (args 1))
      (P := fun raised args => model.GraphRankLe (args 0) raised) targetRank
  have typeTarget : Definable E (Fin.cases 6 (fun _ : Fin 1 => 0))
      (fun args => model.IsGraphType (args 0)) := model.isGraphType_defined _ 0
  exact (typeTarget.imp (bound.imp witness)).all_first

/-- The lifting property holds throughout any represented transitive collection
whose members are fixed graph types. -/
theorem graphRankLift_on_fixed_collection {source : V}
    (fixed : ∀x, E x source → model.GraphFixed x)
    (transitive : model.GraphTransitive source) :
    ∀v, E v source → model.GraphRankLift v := by
  have defined : Definable E (fun _ : Fin 1 => 0)
      (fun args => E (args 0) source → model.GraphRankLift (args 0)) :=
    (Definable.mem_parameter 0 source).imp model.graphRankLift_defined
  apply model.wellFounded_induction model.graphMembership_wellFounded
    (P := fun v => E v source → model.GraphRankLift v) defined
  intro v ih inSource z typeZ below
  have fixedV := fixed v inSource
  have smaller (u : V) (edge : model.GraphMembership u v) : model.GraphRankLift u :=
    ih u edge (transitive v inSource u edge)
  have lowerDefined : Definable E (fun _ : Fin 1 => 0)
      (fun args => model.IsGraphType (args 0) ∧ model.GraphRankLt (args 0) v) :=
    (model.isGraphType_defined _ 0).and
      ((model.graphRankLt_defined (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first v)
  obtain ⟨lower,_,lowerSpec⟩ := model.set_exists
    (P := fun w => model.IsGraphType w ∧ model.GraphRankLt w v) lowerDefined
  have lowerContained : ∀w, E w lower → model.IsGraphType w := fun w hw => ((lowerSpec w).mp hw).1
  have lowerStable : model.GraphStable lower := by
    intro w
    constructor
    · intro member
      obtain ⟨typeW,u,edge,rank⟩ := (lowerSpec w).mp member
      have fixedU := fixed u (transitive v inSource u edge)
      have rankRaised : model.GraphRankLe w (model.graphRaise u) := fixedU.2.symm ▸ rank
      obtain ⟨original,typeOriginal,originalRank,same⟩ := smaller u edge w typeW rankRaised
      exact ⟨original,(lowerSpec original).mpr ⟨typeOriginal,u,edge,originalRank⟩,same⟩
    · rintro ⟨original,member,rfl⟩
      obtain ⟨_,rank⟩ := (lowerSpec original).mp member
      have raisedRank := (model.graphRankLt_raise_iff original v).mpr rank
      rw [fixedV.2] at raisedRank
      exact (lowerSpec _).mpr ⟨model.graphRaise_isGraphType original,raisedRank⟩
  let types : Fin 2 → Int := Fin.cases 6 (fun _ => 0)
  have raise : Definable E types (fun args => model.graphRaise (args 1) = args 0) :=
    model.graphRaise_defined 1 0 rfl
  have highMember : Definable E (fun _ : Fin 1 => 6)
      (fun args => model.GraphMembership (args 0) z) :=
    (model.graphMembership_defined (types := fun _ : Fin 2 => 6) 1 0 rfl).fix_first z
  have member : Definable E types (fun args => model.GraphMembership (args 0) z) :=
    highMember.rename types (fun _ => 0) (by intro i; rfl)
  have lowered := raise.substitute (f := fun args => model.graphRaise (args 0))
    (P := fun raised _ => model.GraphMembership raised z) member
  obtain ⟨chosen,_,chosenSpec⟩ := model.set_exists
    (P := fun w => E w lower ∧ model.GraphMembership (model.graphRaise w) z)
    ((Definable.mem_parameter 0 lower).and lowered)
  obtain ⟨result,typeResult,members⟩ := model.graph_glue_stable_subset
    lowerContained lowerStable (fun w hw => ((chosenSpec w).mp hw).1)
  have rankResult : model.GraphRankLe result v := by
    apply model.graphRank_iff.mpr
    intro w before
    exact ((lowerSpec w).mp ((chosenSpec w).mp ((members w).mp before)).1).2
  have same : model.graphRaise result = z := by
    apply model.graphMembership_extensional (model.graphRaise_isGraphType result) typeZ
    intro w
    constructor
    · intro raisedMember
      obtain ⟨original,before,equal⟩ := (model.graphRaise_members result w).mp raisedMember
      have selected := (chosenSpec original).mp ((members original).mp before)
      exact equal ▸ selected.2
    · intro before
      obtain ⟨upper,upperEdge,rank⟩ := model.graphRank_iff.mp below w before
      obtain ⟨predecessor,edge,raisedPredecessor⟩ := (model.graphRaise_members v upper).mp upperEdge
      have rankRaised : model.GraphRankLe w (model.graphRaise predecessor) :=
        raisedPredecessor.symm ▸ rank
      obtain ⟨original,typeOriginal,originalRank,same⟩ :=
        smaller predecessor edge w (model.graphMembership_source before) rankRaised
      have originalInside : E original lower :=
        (lowerSpec original).mpr ⟨typeOriginal,predecessor,edge,originalRank⟩
      have selected : E original chosen :=
        (chosenSpec original).mpr ⟨originalInside,same.symm ▸ before⟩
      exact (model.graphRaise_members result w).mpr ⟨original,(members original).mpr selected,same⟩
  exact ⟨result,typeResult,rankResult,same⟩

end OpenTuring.Theory.NFU.SetModel
