module
public import OpenTuring.Arithmetic.OmegaZFC
public import OpenTuring.Calibration.Filters.ModelRecovery
public import OpenTuring.SetTheory.Classes.ActiveSets
public import OpenTuring.Calibration.Interpretation.ReadFilterArithmetic

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Calibration

open OpenTuring.Calculus.RelationEquations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.Arithmetic.Interpretation (Reads InterpFacts)

theorem graphTheory_reads {A : Type} [Nonempty A] [structure' : Tarski.Structure GraphLanguage A]
    [Tarski.Structure.Eq GraphLanguage A] (model : A↓[GraphLanguage] ⊧* graphTheory) :
    ∃ (B : Type) (arithmetic : ORingStructure B) (project : A → B),
      ∀ e, @Reads GraphLanguage filterInterpretation A B structure' arithmetic e project := by
  let graphs := graphTheory_has_operations model
  letI : Tarski.Structure FilterLanguage A := OpenTuring.FirstOrder.Relationalization.restoreStructure graphs
  letI : Tarski.Structure.Eq FilterLanguage A := OpenTuring.FirstOrder.Relationalization.restoreStructure_eq graphs
  have restored : @OpenTuring.FirstOrder.Relationalization.graphStructure FilterLanguage A (OpenTuring.FirstOrder.Relationalization.restoreStructure graphs) = structure' :=
    OpenTuring.FirstOrder.Relationalization.restoreStructure_relational graphs
  obtain ⟨C,N,membership⟩ := named_model_of_filterTheory (filterTheory_of_graph model)
  have inhabited := N.operations.inhabited
  let env := fun _ : Nat => Classical.choice inhabited
  have zfc : OpenTuring.Logic.FirstOrder.ZFCModel C.mem := membership ▸ N.recovered_zfc
  obtain ⟨w,omega⟩ := zfc.zf.omega env
  let domain : OmegaDomain (OpenTuring.Logic.FirstOrder.Expanded.zfcExpansion zfc) inhabited := ⟨w,omega⟩
  obtain ⟨default,_⟩ := C.asPoint_onto (env 0)
  refine ⟨domain.Points,inferInstance,readValue C domain,fun e => ?_⟩
  have semantics := reads_filter_arithmetic C domain e default
  change @Reads GraphLanguage filterInterpretation A domain.Points (OpenTuring.FirstOrder.Relationalization.graphStructure (L := FilterLanguage) (A := A)) inferInstance e (readValue C domain)
    at semantics
  rw [restored] at semantics
  exact semantics

theorem graphTheory_proves_of_reads (p : FFL.FirstOrder.Sentence GraphLanguage)
    (valid : ∀ (A B : Type) [Nonempty A] [Tarski.Structure GraphLanguage A] [ORingStructure B]
      (project : A → B), (∀ e, Reads filterInterpretation e project) → A↓[GraphLanguage] ⊧ p) :
    graphTheory ⊢ p := by
  apply Theory.Proof.complete
  apply consequence_iff_eq.mpr
  intro A _ _ _ model
  obtain ⟨B,arithmetic,project,reads⟩ := graphTheory_reads model
  letI : ORingStructure B := arithmetic
  exact valid A B project reads

theorem interpretation_facts : InterpFacts filterInterpretation graphTheory := by
  constructor <;> (
    apply graphTheory_proves_of_reads
    intro A B _ _ _ project interpretation
    have eq (e a b : A) := (interpretation e).eq a b
    have dom (e a : A) := (interpretation e).dom a
    have zero (e a : A) := (interpretation e).zero a
    have one (e a : A) := (interpretation e).one a
    have addition (e a b c : A) := (interpretation e).add a b c
    have multiplication (e a b c : A) := (interpretation e).mul a b c
    have onto : Function.Surjective project := (interpretation (Classical.arbitrary A)).surj
    simp [models_iff,eq,dom,zero,one,addition,multiplication,Semiformula.eval_substs,
      Semiterm.val,Function.comp_def,Matrix.comp_vecCons',Matrix.constant_eq_singleton] <;>
      first | (intros; apply onto) | (intros; exact (onto _).imp fun _ h => h.symm) | (intros; aesop))

end OpenTuring.Calibration
