module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Hulls.HullParameterCodes

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage relativeConstructibleStage_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)
open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A bounded hull query can be read in the whole constructible model
from a fixed stage, its support, and four carrier parameters. -/
def FixedHullRead (C index p word i code n x : V) : Prop :=
  let S := relativeConstructibleStage C index
  x ∈ S ∧ ∃ args, HullTupleRead C p code n args ∧ QueryDetermines S word i args x

def fixedHullReadDef : SetTheorySemisentence 8 :=
  “C index p word i code n x. ∃ S args, !relativeConstructibleStageDef S C index ∧ x ∈ S ∧
    !hullTupleReadDef C p code n args ∧ !queryDeterminesDef S word i args x”

theorem fixedHullRead_defines : Defined (fun v : Fin 8 → V =>
    FixedHullRead (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) fixedHullReadDef :=
  .mk fun v => by
    simp [fixedHullReadDef, FixedHullRead, relativeConstructibleStage_defines.iff, hullTupleRead_defines.iff,
      queryDetermines_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const,
      and_comm, and_left_comm]

theorem Witness.fixed_hull_has_description {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (x : ConstructiblePoint X) (belongs : FixedHullMember X history x.val) :
    letI := class_zf X
    let C := basePoint X
    ∃ index p word i code n : ConstructiblePoint X,
      CommonFixedOrdinal X history index.val ∧ CommonFixedPoint X history p.val ∧
      word ∈ C ∧ i ∈ C ∧ code ∈ C ∧ n ∈ C ∧ FixedHullRead C index p word i code n x ∧
      ∀ y, FixedHullRead C index p word i code n y → y = x := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let γ := w.heightOrdinal.toOrdinal
  obtain ⟨a, p, stageFixed, paramFixed, member⟩ := belongs
  let α := stageFixed.1.toOrdinal
  let index : Point := ⟨a,OpenTuring.SetTheory.Classes.ordinal_in_class X α⟩
  let support : Point := ⟨p,paramFixed.1⟩
  let S := relativeConstructibleStage C index
  let D := insert support (insert C C)
  have transitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have readS : S.val = relativeConstructibleStage X a := TransitiveClass.stage_val_at_ambient_ordinal C transitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) α
  have readD : D.val = insert p (insert X X) := fixed_hull_support_val C support
  obtain ⟨xIn, word, formed, i, hi, params, paramsIn, _, defines⟩ := mem_definableHull.mp member
  obtain ⟨f, fIn, well, _, _, _, eval⟩ := formula_word_in_carrier γ closed w.naturals_below_height formed
  have fCarrier : f ∈ X := w.carrier.symm ▸ fIn
  let codeWord : Point := ⟨f,class_mem C.property fCarrier⟩
  have wellInner : IsFormulaWord codeWord := (class_formula_word_iff codeWord).mpr well
  have iNatural : i ∈ (ω : V) := (show IsTransitive (ω : V) from inferInstance).transitive _ formed.2.1 i hi
  have naturalIn {z : V} (hz : z ∈ (ω : V)) : z ∈ X :=
    w.carrier.symm ▸ cumulativeLevel_mono (le_of_lt γ.lt_succ) _ (w.naturals_below_height _ hz)
  let node : Point := ⟨i, class_mem C.property (naturalIn iNatural)⟩
  have tuple : params ∈ tupleUniverse D.val := readD.symm ▸ paramsIn
  let labels : Point := ⟨params, tuple_in_class D tuple⟩
  obtain ⟨code, hc, n, hn, argsRead, argsUnique⟩ := w.hull_tuple_descriptions closed support labels
    ((class_tuple_iff D labels).mpr tuple)
  have nCarrier : n ∈ C := naturalIn ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn))
  have inStage : x.val ∈ S.val := readS.symm ▸ xIn
  have holds : QueryDetermines S codeWord node labels x := by
    apply (class_hull_query wellInner).mpr
    intro y hy
    apply (eval S.val i _).trans
    rw [readS]
    exact defines y (readS ▸ hy)
  refine ⟨index, support, codeWord, node, code, n, stageFixed, paramFixed, fCarrier, naturalIn iNatural, hc, nCarrier,
    ⟨inStage, labels, argsRead, holds⟩, fun y reads => ?_⟩
  obtain ⟨yIn, args, atArgs, query⟩ := reads
  have same := argsUnique args atArgs
  rw [same] at query
  exact (holds y yIn).mp ((query y yIn).mpr rfl)

/-- Read one description from a shared support tuple. -/
def PackedHullRead (C support left right word i code n x : V) : Prop :=
  FixedHullRead C (znth support left) (znth support right) word i code n x

def packedHullReadDef : SetTheorySemisentence 9 :=
  “C support left right word i code n x. ∃ index p, !znth.dfn index support left ∧ !znth.dfn p support right ∧
    !fixedHullReadDef C index p word i code n x”

theorem packedHullRead_defines : Defined (fun v : Fin 9 → V =>
    PackedHullRead (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) packedHullReadDef :=
  .mk fun v => by simp [packedHullReadDef, PackedHullRead, znth.defined.iff, fixedHullRead_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The descriptions of a finite assignment in the fixed hull class
use a single fixed support and carrier parameters. -/
theorem Witness.fixed_hull_assignment_descriptions {height κ W X U graph history : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (states : ∀ t ∈ (ω : V), IterationState height W X (znth history t)) {k : Nat} :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ args : Fin k → Point, (∀ i, FixedHullMember X history (args i).val) →
      ∃ s : Point, CommonFixedPoint X history s.val ∧ ∃ words nodes codes lengths : Fin k → Point,
        ∀ i : Fin k, words i ∈ C ∧ nodes i ∈ C ∧ codes i ∈ C ∧ lengths i ∈ C ∧
          PackedHullRead C s ((i.castAdd k).val : Point) ((Fin.natAdd k i).val : Point) (words i) (nodes i) (codes i) (lengths i) (args i) ∧
          ∀ y, PackedHullRead C s ((i.castAdd k).val : Point) ((Fin.natAdd k i).val : Point)
            (words i) (nodes i) (codes i) (lengths i) y → y = args i := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro args belongs
  classical
  have description (i : Fin k) := w.fixed_hull_has_description closed (args i) (belongs i)
  choose index p words nodes codes lengths spec using description
  have supportFixed (i : Fin (k + k)) : FixedByIteration X history ((Fin.append index p) i).val := by
    cases i using Fin.addCases with
    | left i =>
      have fixed := (spec i).1.2
      simpa only [Fin.append_left] using fixed
    | right i =>
      have fixed := (spec i).2.1.2
      simpa only [Fin.append_right] using fixed
  obtain ⟨support, stays, reads⟩ := pack_fixed_parameters states (Fin.append index p) supportFixed
  refine ⟨support, ⟨support.property, stays⟩, words, nodes, codes, lengths, fun i => ?_⟩
  obtain ⟨_, _, wordIn, nodeIn, codeIn, lenIn, formula, unique⟩ := spec i
  have stage : znth support ((i.castAdd k).val : Point) = index i := by simpa only [Fin.append_left] using reads (i.castAdd k)
  have parameter : znth support ((Fin.natAdd k i).val : Point) = p i := by simpa only [Fin.append_right] using reads (Fin.natAdd k i)
  unfold PackedHullRead
  rw [stage, parameter]
  exact ⟨wordIn, nodeIn, codeIn, lenIn, formula, unique⟩

end OpenTuring.Theory.I0.Iteration
