module
public import OpenTuring.Theory.NFU.ClassComprehension
public import OpenTuring.SetTheory.Classes.RecurrentPatternBounds

/-! One coherent recurrent trace for an arbitrary represented binary class.
Set-indexed ordinal bounds are proved in the existing square context. The
ambient construction uses homogeneous raw readers and graph-rank overspill;
it never assumes pairing is total on nonfixed graph types. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.SquareRepresentation
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E B Rec : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def RawTracePattern (B : V → V → Prop) (domain pattern index : V) : Prop :=
  ∀x, model.GraphMembership x pattern ↔ model.GraphMembership x domain ∧ B x index

def GoodPatterns (B Rec : V → V → Prop) (bound : V) : Prop :=
  ∃index, model.IsGraphType index ∧ ∀domain,
    model.IsGraphType domain → model.GraphRankLt domain bound →
      ∃pattern, model.IsGraphType pattern ∧ model.RawTracePattern B domain pattern index ∧ Rec domain pattern

theorem rawTracePattern_defined
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => B (args 0) (args 1)))
    {n : Nat} (domain pattern index : Fin n) :
    Definable E (fun _ : Fin n => 0)
      (fun args => model.RawTracePattern B (args domain) (args pattern) (args index)) :=
  ((model.graphMembership_defined (types := fun _ : Fin (n+1) => 0) 0 pattern.succ rfl).iff
    ((model.graphMembership_defined (types := fun _ : Fin (n+1) => 0) 0 domain.succ rfl).and
      (relation.binaryRelation 0 index.succ rfl))).all_first

theorem goodPatterns_defined
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => B (args 0) (args 1)))
    (recurrence : Definable E (fun _ : Fin 2 => 0) (fun args => Rec (args 0) (args 1))) :
    Definable E (fun _ : Fin 1 => 0) (fun args => model.GoodPatterns B Rec (args 0)) := by
  have pattern := (model.isGraphType_defined (fun _ : Fin 4 => 0) 0).and
    ((model.rawTracePattern_defined relation (1 : Fin 4) 0 2).and
      (recurrence.binaryRelation 1 0 rfl))
  have domains := (model.isGraphType_defined (fun _ : Fin 3 => 0) 0).imp
    ((model.graphRankLt_defined 0 2 rfl).imp pattern.ex_first)
  exact ((model.isGraphType_defined (fun _ : Fin 2 => 0) 0).and domains.all_first).ex_first

variable (cs : Axiom E)
include cs

theorem recurrentPattern_reader (b : model.FixedRelation) :
    model.FixedDefinable ((model.fixedSquareContext cs).RecurrentPattern b) := by
  obtain ⟨formula,bound,meaning⟩ := (model.fixedSquareContext cs).recurrentPattern_def b
    (n := 2) (j := 0) (p := 1) (by decide) (by decide)
  apply model.fixed_binaryFormula_defined cs
  exact ⟨[],formula,bound,fun x y => meaning (parameterEnv [] x y)⟩

theorem goodPatterns_on_fixed (b : model.FixedRelation)
    (readsB : ∀x y : model.FixedPoint, b.holds x y ↔ B x.val y.val)
    (readsRec : ∀domain pattern : model.FixedPoint,
      (model.fixedSquareContext cs).RecurrentPattern b domain pattern ↔ Rec domain.val pattern.val)
    {bound : V} (fixedBound : model.GraphFixed bound) : model.GoodPatterns B Rec bound := by
  have below : Definable E (fun _ : Fin 1 => 0)
      (fun args => model.GraphRankLt (args 0) bound) :=
    (model.graphRankLt_defined (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first bound
  obtain ⟨domains,_,domainSpec⟩ := model.set_exists
    (P := fun domain => model.IsGraphType domain ∧ model.GraphRankLt domain bound)
    ((model.isGraphType_defined _ 0).and below)
  have fixedDomains : ∀domain, E domain domains → model.GraphFixed domain := by
    intro domain member
    obtain ⟨typeDomain,rank⟩ := (domainSpec domain).mp member
    exact model.graphRank_initial cs fixedBound typeDomain (model.graphRank_le_of_lt rank)
  obtain ⟨family,fixedFamily,familySpec⟩ := model.graph_glue_fixed fixedDomains
  obtain ⟨index,_,patterns⟩ := (model.fixedSquareContext cs).recurrent_patterns_on_family b ⟨family,fixedFamily⟩
  refine ⟨index.val,index.property.1,?_⟩
  intro domain typeDomain rank
  have fixedDomain := model.graphRank_initial cs fixedBound typeDomain (model.graphRank_le_of_lt rank)
  let point : model.FixedPoint := ⟨domain,fixedDomain⟩
  obtain ⟨pattern,patternSpec,recurrent⟩ := patterns point
    ((familySpec domain).mpr ((domainSpec domain).mpr ⟨typeDomain,rank⟩))
  refine ⟨pattern.val,pattern.property.1,?_,(readsRec point pattern).mp recurrent⟩
  intro x
  constructor
  · intro member
    have fixedX := model.fixed_member (fun source => model.graph_stable_fixed cs (source := source))
      pattern.property member
    obtain ⟨inDomain,related⟩ := (patternSpec ⟨x,fixedX⟩).mp member
    exact ⟨inDomain,(readsB ⟨x,fixedX⟩ index).mp related⟩
  · rintro ⟨inDomain,related⟩
    have fixedX := model.fixed_member (fun source => model.graph_stable_fixed cs (source := source))
      fixedDomain inDomain
    exact (patternSpec ⟨x,fixedX⟩).mpr ⟨inDomain,(readsB ⟨x,fixedX⟩ index).mpr related⟩

/-- For every fixed test set and every internal ordinal bound, the single
constructed trace agrees on that set with a later column of the class. -/
theorem coherent_recurrent_pattern (b : model.FixedRelation) :
    ∃trace, S trace ∧ ∀domain beta : model.FixedPoint,
      Ordinal model.FixedMembership beta →
        ∃index : model.FixedPoint, Ordinal model.FixedMembership index ∧ model.FixedMembership beta index ∧
          ∀x : model.FixedPoint, model.FixedMembership x domain →
            (E x.val trace ↔ b.holds x index) := by
  obtain ⟨B,relation,readsB⟩ := b.defined
  obtain ⟨Rec,recurrence,readsRec⟩ := model.recurrentPattern_reader cs b
  obtain ⟨bound,_,_,good,beyond⟩ := model.graph_overspill cs
    (model.goodPatterns_defined relation recurrence)
    (fun bound fixedBound => model.goodPatterns_on_fixed cs b readsB readsRec fixedBound)
  obtain ⟨rawIndex,_,patterns⟩ := good
  obtain ⟨trace,setTrace,traceSpec⟩ := model.set_exists (P := fun x => B x rawIndex)
    ((relation.binaryRelation (types := fun _ : Fin 2 => 0) 1 0 rfl).fix_first rawIndex)
  refine ⟨trace,setTrace,?_⟩
  intro domain beta betaOrdinal
  obtain ⟨rawPattern,typePattern,rawSpec,rawRecurrence⟩ :=
    patterns domain.val domain.property.1 (beyond domain.val domain.property)
  have fixedPattern : model.GraphFixed rawPattern := by
    apply model.graphRank_initial cs domain.property typePattern
    apply model.graphRank_iff.mpr
    intro x member
    exact ⟨x,((rawSpec x).mp member).1,model.graphRank_refl x⟩
  let pattern : model.FixedPoint := ⟨rawPattern,fixedPattern⟩
  have recurrent := (readsRec domain pattern).mpr rawRecurrence
  obtain ⟨index,indexOrdinal,betaBefore,patternSpec⟩ := recurrent beta betaOrdinal
  refine ⟨index,indexOrdinal,betaBefore,?_⟩
  intro x inDomain
  constructor
  · intro member
    have inPattern := (rawSpec x.val).mpr ⟨inDomain,(traceSpec x.val).mp member⟩
    exact ((patternSpec x).mp inPattern).2
  · intro related
    have inPattern := (patternSpec x).mpr ⟨inDomain,related⟩
    exact (traceSpec x.val).mpr ((rawSpec x.val).mp inPattern).2

/-- The same coherent class can be supplied as a raw graph-type object.
Its trace on fixed arguments has the full recurrence property. -/
theorem coherent_recurrent_class (b : model.FixedRelation) :
    ∃representative, model.IsGraphType representative ∧ ∀domain beta : model.FixedPoint,
      Ordinal model.FixedMembership beta →
        ∃index : model.FixedPoint, Ordinal model.FixedMembership index ∧ model.FixedMembership beta index ∧
          ∀x : model.FixedPoint, model.FixedMembership x domain →
            (model.GraphMembership x.val representative ↔ b.holds x index) := by
  obtain ⟨trace,_,recurrent⟩ := model.coherent_recurrent_pattern cs b
  obtain ⟨representative,typeRepresentative,reading⟩ := model.graph_class_representation_of_definable
    (P := fun x => E x trace) (Definable.mem_parameter 0 trace)
  refine ⟨representative,typeRepresentative,?_⟩
  intro domain beta betaOrdinal
  obtain ⟨index,indexOrdinal,beyond,pattern⟩ := recurrent domain beta betaOrdinal
  exact ⟨index,indexOrdinal,beyond,fun x member =>
    (reading x.val x.property).trans (pattern x member)⟩

end OpenTuring.Theory.NFU.SetModel
