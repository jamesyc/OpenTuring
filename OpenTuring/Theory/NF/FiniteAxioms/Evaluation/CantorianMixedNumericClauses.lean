module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MixedWindow
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianNumericalFlags
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SyntaxWindowEvaluation
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Semantics
import Mathlib.Tactic.FinCases

/-! The three literal mixed-graph clauses. The last proof reads the extra
membership guard only for its numerical bound; its truth is derived from
the full graph before canonical-index agreement is applied. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation lt_iff_mem)
open OpenTuring.Encoding.Pairing.Square
open ClauseBounds
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation Numerical.binaryValue
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.c1_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .c1) numbers cutoff)
    (supportFromFlags : (∀ index, CantorianSelectors.Context.condition ladder top index
        (flagContext ladder top placement base (numbers 0) (numbers 1))) →
      MixedSupport ladder top placement base (numbers 1))
    (indices : NamedIndicesAgree ladder top placement base cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .c1 := by
  have inputBound := member_bound bounded Syntax.p Syntax.y (by
    simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have inputUpper := window.member_at common (code numbers Syntax.p) (code numbers Syntax.y) inputBound 1
  have inputLower := window.member_at common (code numbers Syntax.p) (code numbers Syntax.y) inputBound 0
  have outputReading := window.member_at common (code numbers (Syntax.pair Syntax.p (Syntax.single Syntax.p)))
    (code numbers (Syntax.f 22 Syntax.y (Syntax.image Syntax.y)))
    (member_bound bounded (Syntax.pair Syntax.p (Syntax.single Syntax.p)) (Syntax.f 22 Syntax.y (Syntax.image Syntax.y)) (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 3
  change ((Numerical.signature truth).flags (numbers 0) (numbers 1) ∧
    truth (Tags.evenCode (code numbers Syntax.p) (code numbers Syntax.y))) →
      truth (Tags.evenCode (code numbers (Syntax.pair Syntax.p (Syntax.single Syntax.p)))
        (code numbers (Syntax.f 22 Syntax.y (Syntax.image Syntax.y))))
  rintro ⟨actualFlags,member⟩
  have flagsBound := flag_bounds bounded (by
      intro i; fin_cases i <;>
        simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have flags := window.numeric_flags common (numbers 0) (numbers 1) flagsBound actualFlags
  have upperIn : evalAt ladder top placement base (code numbers Syntax.p) 1 ∈ membersAt ladder top placement base (numbers 1) 1 :=
    inputUpper.mp member
  have lowerIn : evalAt ladder top placement base (code numbers Syntax.p) 0 ∈ membersAt ladder top placement base (numbers 1) 0 :=
    inputLower.mp member
  have aligned := indices (numbers 0) (numbers 1)
    (lt_of_le_of_lt (Tags.evenCode_coordinates _ _).1 (flagsBound 0))
    (lt_of_le_of_lt (Tags.evenCode_coordinates _ _).2 inputBound) flagsBound flags
    (code numbers Syntax.p) (lt_of_le_of_lt (Tags.evenCode_coordinates _ _).1 inputBound) upperIn lowerIn
  have pairReading : evalAt ladder top placement base (code numbers (Syntax.pair Syntax.p (Syntax.single Syntax.p))) 3 =
      orderedObject ladder top (level placement base 1) (level placement base 2) (level placement base 3)
        (evalAt ladder top placement base (code numbers Syntax.p) 1)
        (evalAt ladder top placement base (code numbers (Syntax.single Syntax.p)) 1) :=
    window.eval_pair_code numbers Syntax.p (Syntax.single Syntax.p) 1
  have singleReading : evalAt ladder top placement base (code numbers (Syntax.single Syntax.p)) 1 =
      singletonObject (level placement base 0) (evalAt ladder top placement base (code numbers Syntax.p) 0) :=
    window.eval_single_code numbers Syntax.p 0
  have graphReading : objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (code numbers (Syntax.f 22 Syntax.y (Syntax.image Syntax.y))) 4) (level placement base 3) =
      mixedImage ladder top (fun i : Fin 5 => level placement base i.val)
        (membersAt ladder top placement base (numbers 1) 1) (membersAt ladder top placement base (numbers 1) 0) := by
    simpa only [code_binary,code_image,code_y] using window.mixed_extension (numbers 0) (numbers 1) flags (supportFromFlags flags)
  apply outputReading.mpr
  change evalAt ladder top placement base (code numbers (Syntax.pair Syntax.p (Syntax.single Syntax.p))) 3 ∈
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (code numbers (Syntax.f 22 Syntax.y (Syntax.image Syntax.y))) 4) (level placement base 3)
  rw [pairReading,singleReading,graphReading]
  exact mixedImage_aligned ladder top upperIn lowerIn aligned

theorem Window.c2_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .c2) numbers cutoff)
    (supportFromFlags : (∀ index, CantorianSelectors.Context.condition ladder top index
        (flagContext ladder top placement base (numbers 0) (numbers 1))) →
      MixedSupport ladder top placement base (numbers 1)) :
    cantorianMeaning (Numerical.signature truth) numbers .c2 := by
  have inputReading := window.member_at common (code numbers Syntax.p)
    (code numbers (Syntax.f 22 Syntax.y (Syntax.image Syntax.y)))
    (member_bound bounded Syntax.p (Syntax.f 22 Syntax.y (Syntax.image Syntax.y)) (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 3
  have outputReading := window.member_at common (code numbers (Syntax.first Syntax.p)) (code numbers Syntax.y)
    (member_bound bounded (Syntax.first Syntax.p) Syntax.y (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 1
  change ((Numerical.signature truth).flags (numbers 0) (numbers 1) ∧
    truth (Tags.evenCode (code numbers Syntax.p) (code numbers (Syntax.f 22 Syntax.y (Syntax.image Syntax.y))))) →
      truth (Tags.evenCode (code numbers (Syntax.first Syntax.p)) (code numbers Syntax.y))
  rintro ⟨actualFlags,member⟩
  have flags := window.numeric_flags common (numbers 0) (numbers 1)
    (flag_bounds bounded (by
      intro i; fin_cases i <;>
        simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) actualFlags
  have graphMember := inputReading.mp member
  change evalAt ladder top placement base (code numbers Syntax.p) 3 ∈
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (Numerical.binaryValue 22 (numbers 1) (imageCode (numbers 1))) 4) (level placement base 3) at graphMember
  rw [window.mixed_extension (numbers 0) (numbers 1) flags (supportFromFlags flags)] at graphMember
  have slice : ProperSlice top (fun i : Fin 5 => level placement base i.val) := by
    simpa only [Nat.zero_add] using window.slice_from (length := 3) 0 (by decide)
  have firstIn := mixedImage_first_mem ladder top slice (window.flag_domain_eq (numbers 0) (numbers 1) flags)
    (window.members_typed (numbers 1) 1) (window.members_typed (numbers 1) 0) graphMember
  have projectionReading : evalAt ladder top placement base (code numbers (Syntax.first Syntax.p)) 1 =
      pairProjection ladder top true (level placement base 1) (level placement base 2) (level placement base 3)
        (evalAt ladder top placement base (code numbers Syntax.p) 3) := window.eval_first_code numbers Syntax.p 1
  apply outputReading.mpr
  change evalAt ladder top placement base (code numbers (Syntax.first Syntax.p)) 1 ∈ membersAt ladder top placement base (numbers 1) 1
  rw [projectionReading]
  exact firstIn

theorem Window.c3_meaning (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (numbers : Fin 4 → N) (bounded : Below (.inr .c3) numbers cutoff)
    (supportFromFlags : (∀ index, CantorianSelectors.Context.condition ladder top index
        (flagContext ladder top placement base (numbers 0) (numbers 1))) →
      MixedSupport ladder top placement base (numbers 1))
    (indices : NamedIndicesAgree ladder top placement base cutoff) :
    cantorianMeaning (Numerical.signature truth) numbers .c3 := by
  have inputReading := window.member_at common (code numbers Syntax.p)
    (code numbers (Syntax.f 22 Syntax.y (Syntax.image Syntax.y)))
    (member_bound bounded Syntax.p (Syntax.f 22 Syntax.y (Syntax.image Syntax.y)) (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 3
  have extraBound := member_bound bounded (Syntax.first Syntax.p) Syntax.y (by
    simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have extraUpper := window.member_at common (code numbers (Syntax.first Syntax.p)) (code numbers Syntax.y) extraBound 1
  have extraLower := window.member_at common (code numbers (Syntax.first Syntax.p)) (code numbers Syntax.y) extraBound 0
  have outputReading := window.equal_at common (code numbers Syntax.p)
    (code numbers (Syntax.pair (Syntax.first Syntax.p) (Syntax.single (Syntax.first Syntax.p))))
    (equal_bound bounded Syntax.p (Syntax.pair (Syntax.first Syntax.p) (Syntax.single (Syntax.first Syntax.p))) (by
      simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])) 3
  change ((Numerical.signature truth).flags (numbers 0) (numbers 1) ∧
    truth (Tags.evenCode (code numbers Syntax.p) (code numbers (Syntax.f 22 Syntax.y (Syntax.image Syntax.y))))) →
      truth (Tags.oddCode (code numbers Syntax.p)
        (code numbers (Syntax.pair (Syntax.first Syntax.p) (Syntax.single (Syntax.first Syntax.p)))))
  rintro ⟨actualFlags,member⟩
  have flagsBound := flag_bounds bounded (by
      intro i; fin_cases i <;>
        simp [Numerical.support,Syntax.body,Syntax.cantorianBody,Syntax.flags,Syntax.flag,Syntax.memAtom,Syntax.eqAtom,Syntax.extraGuards,Semiformula.neg,Numerical.atoms])
  have flags := window.numeric_flags common (numbers 0) (numbers 1) flagsBound actualFlags
  have graphMember := inputReading.mp member
  change evalAt ladder top placement base (code numbers Syntax.p) 3 ∈
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (Numerical.binaryValue 22 (numbers 1) (imageCode (numbers 1))) 4) (level placement base 3) at graphMember
  rw [window.mixed_extension (numbers 0) (numbers 1) flags (supportFromFlags flags)] at graphMember
  have slice : ProperSlice top (fun i : Fin 5 => level placement base i.val) := by
    simpa only [Nat.zero_add] using window.slice_from (length := 3) 0 (by decide)
  have sameDomain := window.flag_domain_eq (numbers 0) (numbers 1) flags
  have firstIn := mixedImage_first_mem ladder top slice sameDomain
    (window.members_typed (numbers 1) 1) (window.members_typed (numbers 1) 0) graphMember
  have projectionReading : evalAt ladder top placement base (code numbers (Syntax.first Syntax.p)) 1 =
      pairProjection ladder top true (level placement base 1) (level placement base 2) (level placement base 3)
        (evalAt ladder top placement base (code numbers Syntax.p) 3) := window.eval_first_code numbers Syntax.p 1
  have upperIn : evalAt ladder top placement base (code numbers (Syntax.first Syntax.p)) 1 ∈ membersAt ladder top placement base (numbers 1) 1 := by
    rw [projectionReading]
    exact firstIn
  have lowerIn : evalAt ladder top placement base (code numbers (Syntax.first Syntax.p)) 0 ∈ membersAt ladder top placement base (numbers 1) 0 :=
    extraLower.mp (extraUpper.mpr upperIn)
  have aligned := indices (numbers 0) (numbers 1)
    (lt_of_le_of_lt (Tags.evenCode_coordinates _ _).1 (flagsBound 0))
    (lt_of_le_of_lt (Tags.evenCode_coordinates _ _).2 extraBound) flagsBound flags
    (code numbers (Syntax.first Syntax.p))
    (lt_of_le_of_lt (Tags.evenCode_coordinates _ _).1 extraBound) upperIn lowerIn
  rw [projectionReading] at aligned
  have shape := mixedImage_aligned_shape ladder top slice sameDomain
    (window.members_typed (numbers 1) 1) (window.members_typed (numbers 1) 0) graphMember lowerIn aligned
  have pairReading : evalAt ladder top placement base
      (code numbers (Syntax.pair (Syntax.first Syntax.p) (Syntax.single (Syntax.first Syntax.p)))) 3 =
      orderedObject ladder top (level placement base 1) (level placement base 2) (level placement base 3)
        (evalAt ladder top placement base (code numbers (Syntax.first Syntax.p)) 1)
        (evalAt ladder top placement base (code numbers (Syntax.single (Syntax.first Syntax.p))) 1) :=
    window.eval_pair_code numbers (Syntax.first Syntax.p) (Syntax.single (Syntax.first Syntax.p)) 1
  have singleReading : evalAt ladder top placement base (code numbers (Syntax.single (Syntax.first Syntax.p))) 1 =
      singletonObject (level placement base 0) (evalAt ladder top placement base (code numbers (Syntax.first Syntax.p)) 0) :=
    window.eval_single_code numbers (Syntax.first Syntax.p) 0
  apply outputReading.mpr
  change evalAt ladder top placement base (code numbers Syntax.p) 3 =
    evalAt ladder top placement base (code numbers (Syntax.pair (Syntax.first Syntax.p) (Syntax.single (Syntax.first Syntax.p)))) 3
  rw [pairReading,singleReading,projectionReading]
  exact shape

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
