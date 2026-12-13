module
public import I0_387.Source.ProofTranslation

@[expose] public section

namespace I0_387Native.NamedTransport

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Calculus.SevenHead.Generic OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.Calculus.TaggedExpressions (modelCodes)
open OpenTuring.Calculus.TaggedExpressions.Transpose

noncomputable def nativeEquality (C : CalculusConfig) : EqLogic Nat :=
  (C.rules (V := Nat)).eqLogic (fun n => ⟨n+1, by omega⟩) (fun _ => True)

noncomputable def namedLogic (C : CalculusConfig) : EqLogic Nat where
  toLogic := C.translatedLogic
  E := OpenTuring.Internal.eqc
  ok := fun _ => True
  witness a b h _ _ := by
    simpa [CalculusConfig.translatedLogic, OpenTuring.Internal.codes, nativeEquality,
      NativeHilbert.Rules.eqLogic, NativeHilbert.Rules.hilbert, CalculusConfig.rules,
      ArithmeticCalculus.rules, CalculusConfig.Prov, modelCodes, Codes.ex, Codes.neg] using
      (nativeEquality C).witness a b h trivial trivial
  eVac a b c ca cb _ _ _ := by
    simpa [CalculusConfig.translatedLogic, OpenTuring.Internal.codes, nativeEquality,
      NativeHilbert.Rules.eqLogic, NativeHilbert.Rules.hilbert, CalculusConfig.rules,
      ArithmeticCalculus.rules, CalculusConfig.Prov, modelCodes] using
      (nativeEquality C).eVac a b c ca cb trivial trivial trivial
  memVac a b c ca cb := by
    simpa [CalculusConfig.translatedLogic, OpenTuring.Internal.codes, nativeEquality,
      NativeHilbert.Rules.eqLogic, NativeHilbert.Rules.hilbert, CalculusConfig.rules,
      ArithmeticCalculus.rules, CalculusConfig.Prov, modelCodes] using (nativeEquality C).memVac a b c ca cb
  eSymm a b _ _ := by
    simpa [CalculusConfig.translatedLogic, OpenTuring.Internal.codes, nativeEquality,
      NativeHilbert.Rules.eqLogic, NativeHilbert.Rules.hilbert, CalculusConfig.rules,
      ArithmeticCalculus.rules, CalculusConfig.Prov, modelCodes] using (nativeEquality C).eSymm a b trivial trivial
  eTrans a b c _ _ _ := by
    simpa [CalculusConfig.translatedLogic, OpenTuring.Internal.codes, nativeEquality,
      NativeHilbert.Rules.eqLogic, NativeHilbert.Rules.hilbert, CalculusConfig.rules,
      ArithmeticCalculus.rules, CalculusConfig.Prov, modelCodes] using (nativeEquality C).eTrans a b c trivial trivial trivial

theorem namedLogic_prov (C : CalculusConfig) (p : Nat) :
    (namedLogic C).Prov p ↔ C.Prov (recode p) := Iff.rfl

theorem namedLogic_truth (C : CalculusConfig) : (namedLogic C).Prov 0 := by
  apply (namedLogic_prov C _).mpr
  rw [recode_zero]
  exact OpenTuring.Calculus.SevenHead.Books.Proves.single .truth

theorem namedLogic_all (C : CalculusConfig) (x p : Nat) :
    (namedLogic C).all x p = OpenTuring.Internal.all x p := rfl

theorem namedLogic_refl (C : CalculusConfig) (x : Nat) :
    (namedLogic C).Prov ((namedLogic C).E x x) := by
  simpa [namedLogic, CalculusConfig.translatedLogic, OpenTuring.Internal.codes,
    CalculusConfig.rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, CalculusConfig.Prov, modelCodes]
    using (C.rules (V := Nat)).eq_refl x (x+1) (by omega)

theorem namedLogic_mem_left (C : CalculusConfig) (a b x : Nat) :
    (namedLogic C).Prov ((namedLogic C).imp ((namedLogic C).E a b)
      ((namedLogic C).imp ((namedLogic C).mem a x) ((namedLogic C).mem b x))) := by
  simpa [namedLogic, CalculusConfig.translatedLogic, OpenTuring.Internal.codes,
    CalculusConfig.rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, CalculusConfig.Prov, modelCodes]
    using (C.rules (V := Nat)).mem_left a b x

theorem namedLogic_mem_right (C : CalculusConfig) (a b x : Nat) :
    (namedLogic C).Prov ((namedLogic C).imp ((namedLogic C).E a b)
      ((namedLogic C).imp ((namedLogic C).mem x a) ((namedLogic C).mem x b))) := by
  simpa [namedLogic, CalculusConfig.translatedLogic, OpenTuring.Internal.codes,
    CalculusConfig.rules, ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, CalculusConfig.Prov, modelCodes]
    using (C.rules (V := Nat)).mem_right a b x

end I0_387Native.NamedTransport
