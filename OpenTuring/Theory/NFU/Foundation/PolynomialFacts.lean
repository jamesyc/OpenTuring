module
public import OpenTuring.Theory.NFU.Foundation.NumeralStock
public import OpenTuring.Arithmetic.Interpretation.ClosedGraphSemantics

/-! Fixed source proofs for reading polynomial graphs in the same numeric
domain as the numeral printer. The marker is an arbitrary ambient object.
Only the four numeric inputs are guarded; graph outputs are guarded by the
actual graph formula itself. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.PartitionNumerals
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
open GraphSyntax
open scoped FFL.FirstOrder.Arithmetic

def polynomialCoherenceSentence (term : ArithmeticSemiterm Empty 4) : Sentence language :=
  “∀ e a b c d x y target,
    !predicateDef a → !predicateDef b → !predicateDef c → !predicateDef d →
    !(closedGraph fixedNumeralInterpretation term) x e a b c d →
    !(closedGraph fixedNumeralInterpretation term) y e a b c d →
    (!graphMembershipDef x target ↔ !graphMembershipDef y target)”

def lessThanMembershipSentence : Sentence language :=
  “∀ e a b, !predicateDef a → !predicateDef b →
    (!fixedNumeralInterpretation.lt e a b ↔ !graphMembershipDef a b)”

def polynomialMemberDef (term : ArithmeticSemiterm Empty 4) : Semisentence language 6 :=
  “e a b c d target. ∃ value,
    !(closedGraph fixedNumeralInterpretation term) value e a b c d ∧
    !graphMembershipDef value target”

section Semantics
variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))
variable [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model model.FixedPoint
include model cs infinity

theorem polynomial_graph_value {n : Nat} (term : ArithmeticSemiterm Empty n)
    (marker output : V) (numbers : Fin n → N) :
    (closedGraph fixedNumeralInterpretation term).Evalb
      (output :> marker :> (fun i => (numbers i).val.val)) ↔
        output = (term.val numbers Empty.elim).val.val := by
  exact closedGraph_eval (fixedArithmeticReading model cs infinity) term marker output numbers

omit cs infinity [Tarski.Structure.Eq language V] [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem four_number_values (a b c d : N) :
    (fun i => (![a,b,c,d] i).val.val) = ![a.val.val,b.val.val,c.val.val,d.val.val] := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  rw [Fin.fin_one_eq_zero i]
  rfl

theorem polynomialMember_value (term : ArithmeticSemiterm Empty 4)
    (marker target : V) (a b c d : N) :
    (polynomialMemberDef term).Evalb ![marker,a.val.val,b.val.val,c.val.val,d.val.val,target] ↔
      graphMembershipDef.Evalb ![(term.val ![a,b,c,d] Empty.elim).val.val,target] := by
  have graph (output : V) := polynomial_graph_value model cs infinity term marker output ![a,b,c,d]
  rw [four_number_values] at graph
  have normalized : (polynomialMemberDef term).Evalb
      ![marker,a.val.val,b.val.val,c.val.val,d.val.val,target] ↔ (∃ output : V,
    (closedGraph fixedNumeralInterpretation term).Evalb ![output,marker,a.val.val,b.val.val,c.val.val,d.val.val] ∧
      graphMembershipDef.Evalb ![output,target]) := by
    simp [polynomialMemberDef,Matrix.comp_vecCons'']
  rw [normalized]
  constructor
  · rintro ⟨output,computed,member⟩
    exact (graph output).mp computed ▸ member
  · intro member
    exact ⟨_,(graph _).mpr rfl,member⟩

omit infinity in
theorem numeric_membership_value (a b : N) :
    graphMembershipDef.Evalb ![a.val.val,b.val.val] ↔ a < b := by
  exact (PartitionSyntax.membership_value model cs a.val b.val).trans (lt_iff_mem a b).symm

end Semantics

theorem proves_polynomial_coherence (term : ArithmeticSemiterm Empty 4) :
    withInfinityCS ⊢ polynomialCoherenceSentence term := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b c d x y target : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![b] →
      predicateDef.Evalb ![c] → predicateDef.Evalb ![d] →
      (closedGraph fixedNumeralInterpretation term).Evalb ![x,marker,a,b,c,d] →
      (closedGraph fixedNumeralInterpretation term).Evalb ![y,marker,a,b,c,d] →
      (graphMembershipDef.Evalb ![x,target] ↔ graphMembershipDef.Evalb ![y,target]) := by
    intro marker a b c d x y target pa pb pc pd hx hy
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨b,rfl⟩ := predicate_has_number model cs infinity b pb
    obtain ⟨c,rfl⟩ := predicate_has_number model cs infinity c pc
    obtain ⟨d,rfl⟩ := predicate_has_number model cs infinity d pd
    have graph (output : V) := polynomial_graph_value model cs infinity term marker output ![a,b,c,d]
    rw [four_number_values] at graph
    obtain rfl := (graph x).mp hx
    obtain rfl := (graph y).mp hy
    rfl
  simpa [polynomialCoherenceSentence,models_iff,Matrix.comp_vecCons''] using result

theorem proves_lessThan_membership : withInfinityCS ⊢ lessThanMembershipSentence := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b : V, predicateDef.Evalb ![a] → predicateDef.Evalb ![b] →
      (fixedNumeralInterpretation.lt.Evalb ![marker,a,b] ↔
        graphMembershipDef.Evalb ![a,b]) := by
    intro marker a b pa pb
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨b,rfl⟩ := predicate_has_number model cs infinity b pb
    exact (lt_graph_value model cs infinity marker a b).trans
      (numeric_membership_value model cs a b).symm
  simpa [lessThanMembershipSentence,models_iff] using result

end OpenTuring.Theory.NFU.Foundation.PartitionNumerals
