module
public import OpenTuring.Arithmetic.Interpretation.TypedEq

/-! Typed term graphs with a marker that may contain bound variables.
This is the general substitution interface underlying the existing closed
marker graph `gr`. It does not change the graph's code or interpretation. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable [OpenTuring.FirstOrder.RelationalLanguage Target V]
variable (ι : Interp Target)

noncomputable def markedGraph {n : Nat} (marker : Bootstrapping.Semiterm V Target n)
    (term : Bootstrapping.Semiterm V ℒₒᵣ n) : Bootstrapping.Semiformula V Target (n+1) :=
  ⟨G ι marker.val (n : V) term.val,G_semiformula ι marker.isSemiterm term.val term.isSemiterm⟩

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
@[simp] theorem markedGraph_val {n : Nat} (marker : Bootstrapping.Semiterm V Target n)
    (term : Bootstrapping.Semiterm V ℒₒᵣ n) :
    (markedGraph ι marker term).val = G ι marker.val (n : V) term.val := rfl

theorem markedGraph_subst {n m : Nat} (marker : Bootstrapping.Semiterm V Target n)
    (term : Bootstrapping.Semiterm V ℒₒᵣ n) (arguments : SemitermVec V Target n m) :
    (markedGraph ι marker term).subst arguments.q =
      markedGraph ι (marker.subst arguments) (term.subst (lv ⨟ arguments)) := by
  ext
  have result := G_subst ι (SemitermVec.isSemitermVec (lv ⨟ arguments))
    (varVec_of_relational arguments.isSemitermVec) marker.isSemiterm term.val term.isSemiterm
  simpa [markedGraph,lv_vec_val,SemitermVec.q] using result.symm

theorem markedGraph_at {n : Nat} (marker : Bootstrapping.Semiterm V Target n)
    (term : Bootstrapping.Semiterm V ℒₒᵣ n) (arguments : Fin n → Bootstrapping.Term V Target)
    (output : Bootstrapping.Term V Target) :
    (markedGraph ι marker term).subst (output :> arguments) =
      (gr ι (marker.subst arguments) (term.subst (lv ⨟ arguments))).subst ![output] := by
  have result := congrArg (fun p : Bootstrapping.Semiformula V Target 1 => p.subst ![output])
    (markedGraph_subst ι marker term arguments)
  have shrink : (Bootstrapping.Semiterm.subst ![output]) ⨟
      (Bootstrapping.Semiterm.bShift ⨟ arguments) = arguments := by
    funext i
    exact Bootstrapping.Semiterm.bShift_substs_sing (arguments i) output
  simpa [SemitermVec.q,Bootstrapping.Semiformula.substs_substs,shrink,markedGraph,gr] using result

end OpenTuring.Arithmetic.Interpretation
