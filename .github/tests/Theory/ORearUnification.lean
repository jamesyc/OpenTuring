module
import OTAxiomCheck
import OpenTuring.Theory.ZF.ORear.ToZF.Result
import OpenTuring.Theory.ZF.ORear.Hull.IndexedUnions

/-! The ordinary derivation must work with supplied kits, arbitrary context and
formula, without the arithmetic interpretation or the semantic proof. -/
set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.ORear.Internal.Refutation
  OpenTuring.Theory.ZF.ORear.Internal.LiftDeduction
  OpenTuring.ClassicalProof.Arithmetic.Translation
  OpenTuring.Theory.ZF.ORear.StandardSoundness

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open OpenTuring.Theory.ZF.ORear

variable (kB : BasicSetsKit) (kS : StagesKit) (Γ : List FOFormula)

example : HullWFStmt := hullWF kB kS

example (h : HullWFStmt) : CGB2Inconsistent → ZFInconsistent :=
  zfInconsistent_of_cgb2Inconsistent_of_kits kB kS h

example : ND ZFAx Γ (.ex 0 (fKP 0 1 1 2 3)) :=
  H.kpEx kB Γ 0 1 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (R : FOFormula) (h1 : R.usesVar 1 = false) (h4 : R.usesVar 4 = false)
    (h2 : R.hasBound 2 = false) (h3 : R.hasBound 3 = false) :
    ND ZFAx Γ (.imp (.all 2 (.imp (.mem 2 0) (.ex 4 (.all 3 (.iff (.mem 3 4) R)))))
      (.ex 1 (.all 3 (.iff (.mem 3 1) (.ex 2 (.and (.mem 2 0) R)))))) :=
  H.iunion kB Γ 0 1 2 3 4 R (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) h1 h4 h2 h3

run_cmd OTAxiomCheck.check .subset [`propext, `Quot.sound] [``hullWF, ``zfInconsistent_of_cgb2Inconsistent]
