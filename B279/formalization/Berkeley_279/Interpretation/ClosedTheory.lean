module
public import Berkeley_279.Interpretation.InternalProofWords
public import OpenTuring.Calculus.CGB2.Named.ClosedContext
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Prefix
@[expose] public section

namespace Berkeley_279.NamedTheory
open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.CGB2.Named
open OpenTuring.Calculus.CGB2.Named.ClosedContext OpenTuring.Calculus.CGB2.Named.Debruijn

/-- Four closed assumptions sufficient for every literal-matrix axiom.
Universal closure is uniform, so bound-name reuse needs no special cases. -/
def closedMatrices : List FOFormula := matrices.map (fun p => universal (named (close p)))

def purePrefix (conclusion : Nat) : Nat := (closedMatrices.map toCGB2).reverse.foldr cI conclusion

theorem closedMatrices_closed (p : FOFormula) (present : p ∈ closedMatrices) (x : Nat) :
    p.hasFree x = false := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp present
  exact universal_closed _ x

theorem closedMatrices_proved (p : FOFormula) (present : p ∈ closedMatrices) : ND Axiom [] p := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp present
  exact closeNames_proof (.ax (.inr (.inr ⟨q, hq, rfl⟩))) _

/-- Compile a named proof under precisely the four closed literal premises. -/
theorem context_of_proof {p : FOFormula} (proof : ND Axiom [] p) :
    pureLogic.Ctx (closedMatrices.map toCGB2) (toCGB2 p) := by
  apply OpenTuring.Calculus.CGB2.Named.ClosedContext.compile closedMatrices closedMatrices_closed (proof := proof)
  intro p hp
  rcases hp with base | ⟨x, y, rfl⟩ | ⟨q, hq, rfl⟩
  · exact .thm (cgb2Ax_sound _ base)
  · exact .thm (equalityDefinition_proof x y)
  · have premise : toCGB2 (universal (named (close q))) ∈ closedMatrices.map toCGB2 :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩
    exact .mp (.hyp premise) (.thm (universal_instance _))

/-- Standard named-theory proofs yield pure Hilbert proofs with precisely the
four closed premises retained as an explicit implication prefix. -/
theorem pure_of_proof {p : FOFormula} (proof : ND Axiom [] p) : CGB2Proof (purePrefix (toCGB2 p)) :=
  OpenTuring.Calculus.CGB2.Named.ClosedContext.discharge (context_of_proof proof)

section Arithmetic
open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model OpenTuring.Calculus.CGB2.BeforeAX.Internal
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem certificate_of_proof {p : FOFormula} (proof : ND Axiom [] p) :
    CProofA A (ofNatA A (purePrefix (toCGB2 p))) :=
  OpenTuring.Calculus.CGB2.Proof.Quotation.proof hPA (pure_of_proof proof)

/-- Discharge the four proved literal premises around an arbitrary internal conclusion. -/
theorem compiles_of_internal_certificate {p : A}
    (proof : CProofA A (((closedMatrices.map toCGB2).reverse.map (ofNatA A)).foldr (cIA A) p)) :
    Compiles (Source.extraAxiomsA (A := A)) (swA A hPA p) := by
  apply compiles_certificate_prefix hPA (Source.resetA hPA) _ (proof := proof)
  intro formula present
  obtain ⟨code, hcode, rfl⟩ := List.mem_map.mp present
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hcode)
  exact Interpretation.named_native_compiles hPA (compile (closedMatrices_proved q hq))

end Arithmetic
end Berkeley_279.NamedTheory
