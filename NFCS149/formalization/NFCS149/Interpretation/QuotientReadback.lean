module
public import NFCS149.Interpretation.SplitModel
public import OpenTuring.Calculus.Applicative.FirstOrder.QuotientReadback

/-! Transport of the literal seventh row through the actual split quotient.
Headers are represented by the generic S/Q expression, and their equality to
raw numerical headers is proved by extensionality. For each quotient selector
one raw representative supplies a single diagonal witness valid at every
argument. No congruence of the raw diagonal operation is used.
-/
@[expose] public section

namespace NFCS149.Interpretation.NumericalAlgebra
open OpenTuring.Calculus.Applicative
open NFCS149.Calculus

namespace QuotientReadback
variable {U : Positive → Positive → Prop}
variable (contains : Splitting.Below positiveRelation U)
variable (congruence : Splitting.Congruence signature U)
variable (laws : Splitting.PositiveLaws signature U)

def rawHeader (x : Positive) : Positive := ⟨H x.val,header_positive x.val⟩
def rawBase : Positive := ⟨base,base_positive⟩

def operations : FirstOrder.Operations Positive :=
  RowAlgebra.readbackOperations (s := primitive) (P := PositiveCode) (R := Rel)

def rawRead (f x : Positive) : Positive := operations.read f x
def rawProject (f x : Positive) : Positive := operations.project f x
def rawInitial (f : Positive) : Positive := operations.initial f (signature.argument f f)
def rawSample (f : Positive) : Positive := operations.sample f (signature.argument f f)

theorem readback_laws : FirstOrder.ReadbackLaws operations positiveRelation :=
  positive_readback

include contains

/-- The raw positive header is the represented header in the quotient. -/
theorem header_image (x : Positive) :
    congruence.inj (rawHeader x) =
      Splitting.header (congruence.model laws) (congruence.inj x) :=
  FirstOrder.Quotient.header_image (s := operations) congruence laws
    (readback_laws.weaken contains) x

/-- The positive representative of zero retrieves the value encoded by a header. -/
theorem base_retrieval (x : congruence.Space) :
    (congruence.model laws).app (congruence.inj rawBase)
      (Splitting.header (congruence.model laws) x) =
    Splitting.K (congruence.model laws) x :=
  FirstOrder.Quotient.base_retrieval (s := operations) congruence laws
    (readback_laws.weaken contains) x

/-- Every raw representative contributes an actual diagonal equation in the quotient. -/
theorem diagonal_equation (f : Positive) :
    Splitting.Readback.DiagonalEquation (congruence.model laws) (congruence.inj rawBase)
      (congruence.inj f) (congruence.inj (signature.argument f f)) :=
  FirstOrder.Quotient.diagonal_equation (s := operations) congruence laws
    (readback_laws.weaken contains) f

/-- The same selected diagonal witness works for all arguments of a quotient
selector. Only its selector's representative is chosen. -/
theorem local_readback : Splitting.Readback.Local (congruence.model laws) (congruence.inj rawBase) :=
  FirstOrder.Quotient.local_readback (s := operations) congruence laws
    (readback_laws.weaken contains)

end QuotientReadback

/-- The full split quotient carries both the ordinary algebra and the concrete
local readback law needed for the subsequent Cantorian-set interpretation. -/
theorem readback_quotient_exists (no_contradiction : ¬Generated 2) :
    ∃ (A : Type) (s : Splitting.Signature A) (base : A),
      Splitting.PositiveLaws s Eq ∧ Splitting.Total s ∧
      Splitting.eye s ≠ Splitting.K s (Splitting.eye s) ∧
      (∀x, s.app base (Splitting.header s x) = Splitting.K s x) ∧
      Splitting.Readback.Local s base := by
  obtain ⟨U,contains,congruence,laws,_,separate,splits,_⟩ := split_model no_contradiction
  exact ⟨congruence.Space,congruence.model laws,congruence.inj ⟨NumericalAlgebra.base,base_positive⟩,
    congruence.pass laws,congruence.split laws splits,congruence.nontrivial laws separate,
    QuotientReadback.base_retrieval contains congruence laws,
    QuotientReadback.local_readback contains congruence laws⟩

end NFCS149.Interpretation.NumericalAlgebra
