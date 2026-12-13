module
public import I0_387.Source.NamedLowering
public import OpenTuring.Calculus.SevenHead.Internal.Tait.Alpha

@[expose] public section

/-! Round-trip transport between named sentences and the exact native
Tait compiler, uniformly in the two fixed axioms of the calculus. -/
namespace I0_387Native.NamedTransport
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.Internal.Tait OpenTuring.Calculus.TaggedExpressions.Transpose
open I0_387.Source (put)
open NamedFormula (toSet labels closeOver closedSentence closedSentence_emb relabel termLabel)
open OpenTuring.Calculus.SevenHead.Generic

variable {C : CalculusConfig}
local notation "K" => OpenTuring.Calculus.SevenHead.Generic.EqLogic.toLogic (namedLogic C)
local notation "N" => namedLogic C

private theorem close_proof (p : NamedFormula) (vars : List Nat) (proof : (K).Prov p.code) :
    (K).Prov (p.closeOver vars).code := by
  induction vars with
  | nil => exact proof
  | cons x vars ih => exact (K).gen x ih

private theorem bound_of_label {x : Nat} {vars : List Nat} (present : x ∈ vars) : x ≤ vars.foldr max 0 := by
  induction vars with
  | nil => simp at present
  | cons y ys ih =>
    rcases List.mem_cons.mp present with rfl | rest
    · exact le_max_left _ _
    · exact (ih rest).trans (le_max_right _ _)

private theorem shift_names (p : NamedFormula) (names : Nat → Nat) (offset d : Nat) (s : Nat → Nat) :
    p.relabel (fun i => names (offset + i)) d s = p.relabel names (offset + d) s := by
  induction p generalizing d s with
  | imp a b ha hb => simp only [relabel, ha, hb]
  | all a p hp => simp only [relabel, hp, Nat.add_assoc]
  | _ => rfl

attribute [local irreducible] tr chiS

/-- Convert a derivation before instantiating it with the compiled sentence. -/
private theorem named_of_compiler {p : Nat} (proof : (C.compilerLogic (V := Nat)).Pr p) :
    (K).Prov p :=
  (namedLogic_prov C p).mpr ((C.recoded_eval p).mp proof)

private theorem named_iff_of_compiler {a b : Nat}
    (proof : (C.compilerLogic (V := Nat)).Pr (ciff a b)) : (K).Prov ((K).iff a b) :=
  named_of_compiler (C := C) proof

private theorem standard_start (q d : Nat) (formed : IsUFormula ℒₛₑₜ q) :
    (K).Prov ((K).iff (π₁ (tr ⟪0, 0, 0, 0⟫ q)) (π₁ (tr ⟪0, d, 0, 1⟫ q))) := by
  have empty : len (0 : Nat) = 0 := by simp
  have free : EnvFree (0 : Nat) 0 0 d 1 := by intro i hi; rw [empty] at hi; omega
  have legal : EnvNotRes (0 : Nat) := by intro i hi; rw [empty] at hi; omega
  apply named_iff_of_compiler (C := C)
  exact (tr_alpha (C.compilerLogic (V := Nat)) formed 0 0 d 0 0 1 (by decide) free legal).1

theorem closed_sentence_equivalence (f : NamedFormula) :
    (K).Prov ((K).iff (chiS 0 (⌜f.closedSentence⌝ : Nat)) (f.closeOver f.labels).code) := by
  let p := f.closeOver f.labels
  let term : Nat → SyntacticTerm ℒₛₑₜ := Semiterm.fvar
  let bound := p.labels.foldr max 0 + 1
  let names (i : Nat) := xlab (1 : Nat) (bound + i)
  have injective : Function.Injective names := by
    intro a b same
    have h := (xlab_inj.mp same).2
    omega
  have fresh (i : Nat) : names i ∉ p.labels := by
    intro used
    have smaller := bound_of_label used
    have larger : bound + i < names i := by
      unfold names xlab
      exact lt_succ_iff_le.mpr (le_pair_right _ _)
    dsimp [bound] at larger
    omega
  have standardized := standardize_provable (C := C) p names 0 injective fresh
  rw [p.standardize_eq_relabel names 0 fresh,shift_names,Nat.add_zero] at standardized
  have agrees : p.relabel (xlab 1) bound id = p.relabel (xlab 1) bound (termLabel 0 0 ∘ term) :=
    p.relabel_free_congr (fun i used => (f.closed_names i used).elim)
  rw [agrees] at standardized
  have formed := (Semiformula.quote_isSemiformula (V := Nat) (p.toSet term)).isUFormula
  rw [Sentence.quote_def,f.closedSentence_emb,chiS]
  exact ((Logic.Ctx.thm (standard_start (C := C) _ bound formed)).iffTrans
    ((Logic.Ctx.thm (lowering (C := C) p term 0 0 bound 1 (fun i => by
      simpa [termLabel, term, Semiterm.quote_fvar] using (notRes_ylab (i : Nat))))).iffTrans
      (Logic.Ctx.iffSymm (.thm standardized)))).empty

theorem closed_sentence_compiles (f : NamedFormula) (proof : (K).Prov f.code) :
    C.Prov (recode (chiS 0 (⌜f.closedSentence⌝ : Nat))) :=
  (namedLogic_prov C _).mp (Logic.Ctx.iffMpr (.thm (closed_sentence_equivalence (C := C) f))
    (.thm (close_proof f f.labels proof))).empty

theorem proves_named_closure (f : NamedFormula) (proof : (K).Prov f.code) :
    C.searchedTheory ⊢ f.closedSentence := by
  apply (C.compilerLogic (V := Nat)).proves_of_compiled
  exact (C.recoded_eval _).mpr (closed_sentence_compiles f proof)

end I0_387Native.NamedTransport
