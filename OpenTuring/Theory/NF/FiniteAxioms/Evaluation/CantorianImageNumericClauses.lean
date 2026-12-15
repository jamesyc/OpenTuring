module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CoreEvaluationOperations
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianTypedImages
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianNumericalFlags
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SyntaxWindowEvaluation
import Mathlib.Tactic.FinCases

/-! The three numerical singleton-image clauses. The atom bounds come
from their literal finite support, and their truth follows from the actual
image and singleton-preimage constructions in a proper window. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open ClauseBounds
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation Numerical.binaryValue
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.image_code_zero (window : Window top placement base) (numbers : Fin 4 → N) (term : Syntax.Term) :
    evalAt ladder top placement base (code numbers (Syntax.image term)) 2 =
      singletonImageObject ladder top (fun i : Fin 3 => level placement base i.val)
        (evalAt ladder top placement base (code numbers term) 1) := by
  have reading := window.eval_singletonImage (ladder := ladder) (code numbers term) 0 0
  change evalAt ladder top placement base (Numerical.binaryValue 18 (code numbers term) 0) 2 =
    singletonImageObject ladder top (fun i : Fin 3 => level placement base (0+i.val))
      (evalAt ladder top placement base (code numbers term) 1) at reading
  simpa only [code_image,imageCode,Nat.zero_add] using reading

theorem Window.extract_code_zero (window : Window top placement base) (numbers : Fin 4 → N) (term : Syntax.Term) :
    evalAt ladder top placement base (code numbers (Syntax.f 15 term Syntax.z)) 0 =
      singletonPreimageObject ladder top ![level placement base 0,level placement base 1]
        (evalAt ladder top placement base (code numbers term) 1) := by
  have stages : prefixLevels (levels placement base) (by decide : 0 ≤ 4) =
      ![level placement base 0,level placement base 1] := by
    funext i
    fin_cases i <;> rfl
  simpa only [code_binary,code_zero,stages] using window.eval_singletonPreimage (ladder := ladder) (code numbers term) 0

theorem Window.u1a_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .u1a) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .u1a := by
  have inputReading := window.member_at common (code numbers Syntax.y) (code numbers (Syntax.image Syntax.x))
    (member_bound bounded Syntax.y (Syntax.image Syntax.x) (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 1
  have outputReading := window.equal_at common (code numbers Syntax.y) (code numbers (Syntax.single (Syntax.f 15 Syntax.y Syntax.z)))
    (equal_bound bounded Syntax.y (Syntax.single (Syntax.f 15 Syntax.y Syntax.z)) (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 1
  change truth (Tags.evenCode (code numbers Syntax.y) (code numbers (Syntax.image Syntax.x))) →
    truth (Tags.oddCode (code numbers Syntax.y) (code numbers (Syntax.single (Syntax.f 15 Syntax.y Syntax.z))))
  intro member
  have actualMember := inputReading.mp member
  change evalAt ladder top placement base (code numbers Syntax.y) 1 ∈ objectExtension (pool ladder top) (books ladder top)
    (decoders ladder top) (evalAt ladder top placement base (code numbers (Syntax.image Syntax.x)) 2) (level placement base 1) at actualMember
  rw [window.image_code_zero numbers Syntax.x] at actualMember
  have slice : ProperSlice top (fun i : Fin 3 => level placement base i.val) := by
    simpa only [Nat.zero_add] using window.slice_from (length := 1) 0 (by decide)
  have actual := CantorianTypedImages.image_extract ladder top slice
    (window.eval_typed (code numbers Syntax.x) 1) (window.eval_typed (code numbers Syntax.y) 1) actualMember
  have singleReading : evalAt ladder top placement base (code numbers (Syntax.single (Syntax.f 15 Syntax.y Syntax.z))) 1 =
      singletonObject (level placement base 0) (evalAt ladder top placement base (code numbers (Syntax.f 15 Syntax.y Syntax.z)) 0) :=
    window.eval_single_code numbers (Syntax.f 15 Syntax.y Syntax.z) 0
  apply outputReading.mpr
  change evalAt ladder top placement base (code numbers Syntax.y) 1 =
    evalAt ladder top placement base (code numbers (Syntax.single (Syntax.f 15 Syntax.y Syntax.z))) 1
  rw [singleReading,window.extract_code_zero]
  exact actual.1

theorem Window.u1b_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .u1b) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .u1b := by
  have inputReading := window.member_at common (code numbers Syntax.y) (code numbers (Syntax.image Syntax.x))
    (member_bound bounded Syntax.y (Syntax.image Syntax.x) (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 1
  have outputReading := window.member_at common (code numbers (Syntax.f 15 Syntax.y Syntax.z)) (code numbers Syntax.x)
    (member_bound bounded (Syntax.f 15 Syntax.y Syntax.z) Syntax.x (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 0
  change truth (Tags.evenCode (code numbers Syntax.y) (code numbers (Syntax.image Syntax.x))) →
    truth (Tags.evenCode (code numbers (Syntax.f 15 Syntax.y Syntax.z)) (code numbers Syntax.x))
  intro member
  have actualMember := inputReading.mp member
  change evalAt ladder top placement base (code numbers Syntax.y) 1 ∈ objectExtension (pool ladder top) (books ladder top)
    (decoders ladder top) (evalAt ladder top placement base (code numbers (Syntax.image Syntax.x)) 2) (level placement base 1) at actualMember
  rw [window.image_code_zero numbers Syntax.x] at actualMember
  have slice : ProperSlice top (fun i : Fin 3 => level placement base i.val) := by
    simpa only [Nat.zero_add] using window.slice_from (length := 1) 0 (by decide)
  have actual := CantorianTypedImages.image_extract ladder top slice
    (window.eval_typed (code numbers Syntax.x) 1) (window.eval_typed (code numbers Syntax.y) 1) actualMember
  apply outputReading.mpr
  change evalAt ladder top placement base (code numbers (Syntax.f 15 Syntax.y Syntax.z)) 0 ∈
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (code numbers Syntax.x) 1) (level placement base 0)
  rw [window.extract_code_zero]
  exact actual.2

theorem Window.u2_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .u2) numbers cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .u2 := by
  have inputReading := window.member_at common (code numbers Syntax.y) (code numbers Syntax.x)
    (member_bound bounded Syntax.y Syntax.x (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 0
  have outputReading := window.member_at common (code numbers (Syntax.single Syntax.y)) (code numbers (Syntax.image Syntax.x))
    (member_bound bounded (Syntax.single Syntax.y) (Syntax.image Syntax.x) (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 1
  change truth (Tags.evenCode (code numbers Syntax.y) (code numbers Syntax.x)) →
    truth (Tags.evenCode (code numbers (Syntax.single Syntax.y)) (code numbers (Syntax.image Syntax.x)))
  intro member
  have actualMember := inputReading.mp member
  have slice : ProperSlice top (fun i : Fin 3 => level placement base i.val) := by
    simpa only [Nat.zero_add] using window.slice_from (length := 1) 0 (by decide)
  have actual := CantorianTypedImages.image_singleton ladder top slice
    (window.eval_typed (code numbers Syntax.x) 1) (window.eval_typed (code numbers Syntax.y) 0) actualMember
  have singleReading : evalAt ladder top placement base (code numbers (Syntax.single Syntax.y)) 1 =
      singletonObject (level placement base 0) (evalAt ladder top placement base (code numbers Syntax.y) 0) :=
    window.eval_single_code numbers Syntax.y 0
  apply outputReading.mpr
  change evalAt ladder top placement base (code numbers (Syntax.single Syntax.y)) 1 ∈ objectExtension (pool ladder top)
    (books ladder top) (decoders ladder top) (evalAt ladder top placement base (code numbers (Syntax.image Syntax.x)) 2) (level placement base 1)
  rw [singleReading,window.image_code_zero]
  exact actual

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
