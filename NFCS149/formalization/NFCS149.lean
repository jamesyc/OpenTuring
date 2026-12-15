module

public import NFCS149.Machine
public import NFCS149.Boot
public import NFCS149.Hardware
public import NFCS149.Arithmetic
public import NFCS149.Installation
public import NFCS149.Commands
public import NFCS149.Scheduler
public import NFCS149.ColdStack
public import NFCS149.Controller.WireChecked
public import NFCS149.Calibration
public import NFCS149.Nonhalting
public import NFCS149.PositiveUnprovability
public import NFCS149.ModelCommand
public import NFCS149.ModelStartup
public import NFCS149.ModelPhysicalStartup
public import NFCS149.ModelCalibration
public import NFCS149.ModelSourceSafety
public import NFCS149.ModelCompleteness
public import NFCS149.InternalRefutationCalibration
public import NFCS149.ArithmeticCompanion
public import NFCS149.IndependenceReduction
public import NFCS149.Independence
public import NFCS149.Interpretation.Diagonal
public import NFCS149.Interpretation.NFModel
public import NFCS149.Interpretation.FixedZF
public import NFCS149.Interpretation.NumericalCantorian

/-! Assembly of the literal-machine calibration, its equivalence to internal
numerical derivability in every PA model, and exact NF+CS consistency
calibration. Independence uses the proved source finite-bank theorem and
retains the explicit consistency and arithmetic soundness assumptions.
The verification records are in ../docs/verification.md. -/
