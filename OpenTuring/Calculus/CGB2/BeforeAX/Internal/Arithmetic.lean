module
public import OpenTuring.Calculus.CGB2.Internal.Operations
public import OpenTuring.Arithmetic.BetaTraces
@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model

variable {A : Type*} [L_arith.Structure A]

noncomputable def StepCode (E : AxiomPrefix A) (s t : A) : Prop :=
  (stepEnumerator (arithmeticOperations A)) E (decodeEnumeratorState A s) = some (decodeEnumeratorState A t)

noncomputable def Reaches (E : AxiomPrefix A) (k a b : A) (start finish : EnumeratorState A) : Prop :=
  OpenTuring.Arithmetic.BetaTraces.Trace (StepCode E) k a b
    (encodeEnumeratorState A start) (encodeEnumeratorState A finish)

def Halts (E : AxiomPrefix A) : Prop :=
  ∃ (k a b : A) (finish : EnumeratorState A), Reaches E k a b ((initialState (arithmeticOperations A))) finish ∧ (stepEnumerator (arithmeticOperations A)) E finish = none

noncomputable def TailStepCode (E : AxiomPrefix A) (s t : A) : Prop :=
  ∃ w, cFstA A s = succA A w ∧ (stepWord (arithmeticOperations A)) E w (decodeMemory A (cSndA A s)) =
    some (cFstA A t, decodeMemory A (cSndA A t))

noncomputable def TailReaches (E : AxiomPrefix A) (k a b tail mem lastTail lastMem : A) : Prop :=
  OpenTuring.Arithmetic.BetaTraces.Trace (TailStepCode E) k a b
    (cPairA A tail mem) (cPairA A lastTail lastMem)

def TailExecSome (E : AxiomPrefix A) (tail : A) (start finish : Memory A) : Prop :=
  ∃ k a b, TailReaches E k a b tail (encodeMemory A start) (zeroA A) (encodeMemory A finish)

def TailExecNone (E : AxiomPrefix A) (tail : A) (start : Memory A) : Prop :=
  ∃ k a b w last, TailReaches E k a b tail (encodeMemory A start) (succA A w) last ∧
    (stepWord (arithmeticOperations A)) E w (decodeMemory A last) = none

def TailRunsTo (E : AxiomPrefix A) (tail : A) (start finish : Memory A) : Prop :=
  TailExecSome E tail start finish ∨ TailExecNone E tail start

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
