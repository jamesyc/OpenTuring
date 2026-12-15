module
import OpenTuring.Theory.ZF.ORear.Internal.ZFToCGB2
import OpenTuring.Theory.ZF.ORear.Internal.StagesAndHull

/-! The schematic route needs inspectable proof data. A restriction requiring
no embedded ordinary derivations is not the same as the raw-axiom restriction. -/
set_option warningAsError true
open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear
open OpenTuring.Theory.ZF.ORear.Internal
open OpenTuring.Theory.ZF.ORear.Internal.Hull

example : d_hull0.predLenOK = true := d_hull0_predLenOK
example : FOFormulaP.ctxFreshVar [fWFP k0 h0] ≤ d_hull0.varBound :=
  d_hull0.freshVar_le_varBound.2

private def repl : NDP ZFAxP [] (foAxRepP (.pred 7 [3, 2])) := .ax (.rep _)

example : NDP (fun ψ ↦ ZFAxP ψ ∧ ψ.freshVar ≤ repl.varBound) [] (foAxRepP (.pred 7 [3, 2])) :=
  repl.restrictBound repl.varBound (Nat.le_refl _) rfl

example : (NDP.ofPure (Γ₀ := []) (φ₀ := .eq 8 8) (Ax := ZFAxP)
    (fun _ => ZFAxP.ofPure) (.eqRefl 8)).noPure = false := rfl

private def raw : NDP AxPRaw [] (.eq 8 8) := liftCGB2 (ψ₀ := .eq 8 8) (.eqRefl 8)
example : (restrictBound_axPRaw raw 9 (Nat.le_refl 9)).varBound = 9 := rfl

-- A raw proof with an embedded ordinary derivation must retain its evidence;
-- this transformation does not manufacture a ZF-to-raw embedding.
private def embedded (h : ∀ ψ, ZFAx ψ → AxPRaw (toFormulaP ψ)) :
    NDP AxPRaw [] (.eq 8 8) :=
  NDP.ofPure (Γ₀ := []) (φ₀ := .eq 8 8) h (.eqRefl 8)

variable (h : ∀ ψ, ZFAx ψ → AxPRaw (toFormulaP ψ))

example : (restrictBound_axPRaw (embedded h) 9 (Nat.le_refl 9)).noPure = false := rfl

example {Γ φ} (d : NDP AxPRaw Γ φ) (B : Nat) (hb : d.varBound ≤ B) :
    (restrictBound_axPRaw d B hb).varBound = d.varBound :=
  varBound_restrictBound_axPRaw d B hb

open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM OpenTuring.Arithmetic.Model
variable {M : Type} [PAStructure M] [PAModel M]

example : MZFInconsistent M → OpenTuring.Arithmetic.Model.CInconsistentA (PAM M) :=
  mzfInconsistent_to_cInconsistentA
example : OpenTuring.Arithmetic.Model.CInconsistentA (PAM M) → MZFInconsistent M :=
  cInconsistentA_to_mzfInconsistent

-- The fixed arithmetic witness must stay schematic. Only the ordinary adapter
-- can delegate pure instances to supplied separation and replacement proofs.
example : basicSetsKitP.sep = OpenTuring.Theory.ZF.ORear.Internal.Hull.sepStmt := rfl
example : basicSetsKitP.rep = OpenTuring.Theory.ZF.ORear.Internal.Hull.repStmt := rfl

example (k : OpenTuring.Theory.ZF.ORear.BasicSetsKit) :
    (liftBasicSetsKit k).sep [] 0 1 2 (.mem 0 2) (by decide) (by decide) (by decide) rfl rfl =
      NDP.ofPure (fun _ => ZFAxP.ofPure)
        (k.sep [] 0 1 2 (.mem 0 2) (by decide) (by decide) (by decide) rfl rfl) := rfl

example (k : OpenTuring.Theory.ZF.ORear.BasicSetsKit) :
    (liftBasicSetsKit k).sep [] 0 1 2 (.pred 4 [2, 0] (by decide)) (by decide) (by decide) (by decide) rfl rfl =
      basicSetsKitP.sep [] 0 1 2 (.pred 4 [2, 0] (by decide)) (by decide) (by decide) (by decide) rfl rfl := rfl

example (k : OpenTuring.Theory.ZF.ORear.BasicSetsKit) :
    (liftBasicSetsKit k).rep [] 0 1 2 3 4 (.eq 2 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl =
      NDP.ofPure (fun _ => ZFAxP.ofPure)
        (k.rep [] 0 1 2 3 4 (.eq 2 4)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl) := rfl

example (k : OpenTuring.Theory.ZF.ORear.BasicSetsKit) :
    (liftBasicSetsKit k).rep [] 0 1 2 3 4 (.pred 5 [2, 4] (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl =
      basicSetsKitP.rep [] 0 1 2 3 4 (.pred 5 [2, 4] (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl := rfl

-- Apply the same check to both schema-valued fields of the stage kit.
example (k : BasicSetsKitP) : (stagesKitP k).coll = schematicColl k := rfl
example (k : BasicSetsKitP) : (stagesKitP k).minWit = schematicMinWit k := rfl

variable (b : OpenTuring.Theory.ZF.ORear.BasicSetsKit) (s : OpenTuring.Theory.ZF.ORear.StagesKit)

example : (liftStagesKit b s).coll [] 4 0 1 2 3 (.mem 2 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl =
    NDP.ofPure (fun _ => ZFAxP.ofPure)
        (s.coll [] 4 0 1 2 3 (.mem 2 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl) := rfl

example : (liftStagesKit b s).coll [] 4 0 1 2 3 (.pred 8 [2, 3] (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl =
    schematicColl (liftBasicSetsKit b) [] 4 0 1 2 3 (.pred 8 [2, 3] (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl := rfl

example : (liftStagesKit b s).minWit [] 4 0 1 2 3 (.mem 0 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl =
    NDP.ofPure (fun _ => ZFAxP.ofPure)
        (s.minWit [] 4 0 1 2 3 (.mem 0 0)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl) := rfl

example : (liftStagesKit b s).minWit [] 4 0 1 2 3 (.pred 9 [0, 0, 0] (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl =
    schematicMinWit (liftBasicSetsKit b) [] 4 0 1 2 3 (.pred 9 [0, 0, 0] (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl := rfl
