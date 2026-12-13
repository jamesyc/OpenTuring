module
public import Berkeley_279.Theory.Axiom
public import OpenTuring.Logic.Membership.SigmaReading
@[expose] public section

namespace Berkeley_279.Theory
open OpenTuring.Logic.Membership OpenTuring.Logic.FirstOrder OpenTuring.Arithmetic.Syntax

def RepresentsArithmetic (phi : SigmaFormula) (sentence : Formula) : Prop :=
  Closed sentence ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
    ∀ s env, (∀ i, OpenTuring.SetTheory.Arithmetic.NatObject E (env i)) →
      (eval E sentence s ↔ phi.internalEval E env)

/-- The arithmetic soundness hypothesis of the published machine statement. -/
def ArithmeticSigma1Sound : Prop :=
  ∀ phi, phi.bound 0 → ∀ sentence, RepresentsArithmetic phi sentence →
    Provable sentence → ∀ env : Nat → Nat, phi.value env

/-- Interpret the frozen statement hypothesis through the generic assignment-space API. -/
theorem sharedSoundness (sound : ArithmeticSigma1Sound) : sigmaReading.{0}.Sound Axiom := by
  intro phi scope sentence represents proof env
  apply sound phi scope sentence ?_ proof env
  exact ⟨represents.1, fun V E inhabited model s values natural =>
    represents.2 V E inhabited model s (fun i => ⟨values i, natural i⟩)⟩

theorem provable_valid {V : Type} {mem : V → V → Prop} (model : Model mem)
    {p : Formula} (proved : Provable p) (env : Nat → V) : eval mem p env :=
  OpenTuring.Logic.Membership.Theory.provable_valid mem model proved env

theorem consistent_of_arithmetic_soundness (sound : ArithmeticSigma1Sound) : Consistent :=
  sigmaReading.consistent_of_soundness Axiom (sharedSoundness sound)
end Berkeley_279.Theory
