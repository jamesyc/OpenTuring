module
public import OpenTuring.SetTheory.Graphs.ModelEmbedding
public import OpenTuring.SetTheory.Graphs.RelationalMap

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory.Graph

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

def RowSatisfies (arity count rows stage index env : V) : Prop :=
  ∃ sat, Internal.TruthSet memRel arity count rows stage sat ∧ OpenTuring.SetTheory.Arithmetic.At memRel sat index env

/-- The part of a preserved finite relational language used for extracting
internal elementary restrictions. Syntax and assignments are actual sets. -/
structure TruthMap (w D N j : V) : Prop where
  ambient : IsTransitive N
  domain_in : D ∈ N
  omega : OpenTuring.SetTheory.Arithmetic.Omega memRel w
  function : j ∈ N ^ N
  member : ∀ x y u v, ⟨x,u⟩ₖ ∈ j → ⟨y,v⟩ₖ ∈ j → x ∈ y → u ∈ v
  fixed_domain : ⟨D,D⟩ₖ ∈ j
  fixed_natural : ∀ x ∈ w, ⟨x,x⟩ₖ ∈ j
  fixed_rows : ∀ a c r, Internal.SyntaxCode memRel w a c r → ⟨r,r⟩ₖ ∈ j
  pair : ∀ x y p u v q, ⟨x,u⟩ₖ ∈ j → ⟨y,v⟩ₖ ∈ j → ⟨p,q⟩ₖ ∈ j →
    p = ⟨x,y⟩ₖ → q = ⟨u,v⟩ₖ
  assignment_in : ∀ a M f, a ∈ w → M ⊆ D → Internal.FunctionInto memRel f a M → f ∈ N
  assignment : ∀ a M f f', a ∈ w → M ⊆ D → ⟨M,M⟩ₖ ∈ j → ⟨f,f'⟩ₖ ∈ j →
    Internal.FunctionInto memRel f a M → Internal.FunctionInto memRel f' a M
  truth : ∀ a c r M i f f', Internal.SyntaxCode memRel w a c r → M ⊆ D → i ∈ c →
    ⟨M,M⟩ₖ ∈ j → ⟨f,f'⟩ₖ ∈ j →
    Internal.FunctionInto memRel f a M → Internal.FunctionInto memRel f' a M →
      (RowSatisfies a c r M i f ↔ RowSatisfies a c r M i f')

namespace TruthMap

variable {w D N j : V} (h : TruthMap w D N j)

noncomputable def domainRestriction (j M : V) : V :=
  (zfContext (V := V)).restrictGraph j M

private theorem reading {M x y : V} :
    OpenTuring.SetTheory.Arithmetic.At memRel (domainRestriction j M) x y ↔ x ∈ M ∧ ⟨x,y⟩ₖ ∈ j := by
  exact (OpenTuring.SetTheory.Membership.Restricts.value ((zfContext (V := V)).restricts_canonical j M)).trans
    (and_congr Iff.rfl (Arithmetic.at_iff j x y))

include h

private theorem mapped_in {M x y : V} (fixed : ⟨M,M⟩ₖ ∈ j)
    (hx : x ∈ M) (value : ⟨x,y⟩ₖ ∈ j) : y ∈ M :=
  h.member x M y M value fixed hx

private theorem restrict_maps {M : V} (fixed : ⟨M,M⟩ₖ ∈ j) :
    Internal.FunctionInto memRel (domainRestriction j M) M M := by
  have mIn : M ∈ N := (mem_of_mem_functions h.function fixed).1
  have all : OpenTuring.SetTheory.Arithmetic.FunctionOn memRel j N := by
    exact (Arithmetic.functionOn_iff j N).mpr
      ⟨IsFunction.of_mem h.function, domain_eq_of_mem_function h.function⟩
  have sub : M ⊆ N := h.ambient.transitive M mIn
  refine ⟨OpenTuring.SetTheory.Membership.Restricts.function all sub
    ((zfContext (V := V)).restricts_canonical j M), fun x hx y hy => ?_⟩
  exact h.mapped_in fixed hx (reading.mp hy).2

private theorem assignment_image {a M f g : V} (aNat : a ∈ w) (subset : M ⊆ D)
    (fixed : ⟨M,M⟩ₖ ∈ j) (source : Internal.FunctionInto memRel f a M)
    (target : Internal.FunctionInto memRel g a M)
    (mapped : Internal.MappedAssignment memRel a (domainRestriction j M) f g) :
    ⟨f,g⟩ₖ ∈ j := by
  obtain ⟨f',fMap,_⟩ := exists_unique_of_mem_function h.function f (h.assignment_in a M f aNat subset source)
  have typeF := h.assignment a M f f' aNat subset fixed fMap source
  have mIn : M ∈ N := (mem_of_mem_functions h.function fixed).1
  have graphValue (i : V) (hi : i ∈ a) : ∃ y,
      OpenTuring.SetTheory.Arithmetic.At memRel f' i y ∧ OpenTuring.SetTheory.Arithmetic.At memRel g i y := by
    obtain ⟨x,atX,_⟩ := source.1.1 i hi
    have xM := source.2 i hi x atX
    have xN := h.ambient.transitive M mIn x xM
    obtain ⟨y,yMap,_⟩ := exists_unique_of_mem_function h.function x xN
    have iMap := h.fixed_natural i ((zfContext (V := V)).omega_ordinal h.omega |>.transitive a aNat i hi)
    have pairIn := h.ambient.transitive f (h.assignment_in a M f aNat subset source) _
      ((Arithmetic.at_iff f i x).mp atX)
    obtain ⟨q,qMap,_⟩ := exists_unique_of_mem_function h.function _ pairIn
    have pairEq := h.pair i x ⟨i,x⟩ₖ i y q iMap yMap qMap rfl
    have inF := h.member ⟨i,x⟩ₖ f q f' qMap fMap ((Arithmetic.at_iff f i x).mp atX)
    rw [pairEq] at inF
    exact ⟨y,(Arithmetic.at_iff f' i y).mpr inF,
      mapped i hi x y atX (reading.mpr ⟨xM,yMap⟩)⟩
  have same : f' = g := by
    apply (zfContext (V := V)).function_ext typeF.1 target.1
    intro i y hi
    obtain ⟨common,fromF,fromG⟩ := graphValue i hi
    obtain ⟨_,_,oneF⟩ := typeF.1.1 i hi
    obtain ⟨_,_,oneG⟩ := target.1.1 i hi
    exact ⟨fun read => ((oneF y read).trans (oneF common fromF).symm).symm ▸ fromG,
      fun read => ((oneG y read).trans (oneG common fromG).symm).symm ▸ fromF⟩
  exact same ▸ fMap

theorem restrict_coded {M : V} (subset : M ⊆ D) (fixed : ⟨M,M⟩ₖ ∈ j) :
    CodedSelfEmbedding w M (domainRestriction j M) := by
  refine ⟨h.omega,h.restrict_maps fixed,?_⟩
  intro a c r code
  let Z := zfContext (V := V)
  obtain ⟨space,sat,_,_,table⟩ := Z.truthSet_exists h.omega code M
  refine ⟨sat,table,?_⟩
  intro i hi f g source target mapped
  have inGraph := h.assignment_image code.1 subset fixed source target mapped
  have preserved := h.truth a c r M i f g code subset hi fixed inGraph source target
  have eval_at (env : V) (typed : Internal.FunctionInto memRel env a M) :
      RowSatisfies a c r M i env ↔ OpenTuring.SetTheory.Arithmetic.At memRel sat i env :=
    ⟨fun ⟨other,otherTable,reading⟩ =>
      (Z.truth_value_unique h.omega code otherTable table i hi env typed).mp reading,
      fun reads => ⟨sat,table,reads⟩⟩
  exact (eval_at f source).symm.trans (preserved.trans (eval_at g target))

theorem restrictable (transD : IsTransitive D) :
    ∃ r, RestrictableEmbedding w D r ∧ ∀ x y,
      OpenTuring.SetTheory.Arithmetic.At memRel r x y ↔ x ∈ D ∧ ⟨x,y⟩ₖ ∈ j := by
  refine ⟨domainRestriction j D,⟨h.restrict_coded (subset_refl D) h.fixed_domain,?_⟩,fun _ _ => reading⟩
  intro M mD _ fixed
  have sub := transD.transitive M mD
  have fixedJ := (reading.mp fixed).2
  refine ⟨domainRestriction j M,h.restrict_coded sub fixedJ,fun x y => reading.trans ?_⟩
  constructor
  · rintro ⟨hx,hj⟩
    exact ⟨hx,h.mapped_in fixedJ hx hj,reading.mpr ⟨sub x hx,hj⟩⟩
  · rintro ⟨hx,_,hD⟩
    exact ⟨hx,(reading.mp hD).2⟩

end TruthMap
end OpenTuring.SetTheory.Graph
