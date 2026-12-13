module
public import OpenTuring.Search.RewriteClosure

public import OpenTuring.Calculus.GuardedEquations.Search.TrialChecker
public import OpenTuring.Calculus.RelationEquations.Guarded.Ground

/-! Soundness and completeness of numerical trial chains for the guarded equations. -/

@[expose] public section

open OpenTuring.Rewriting.Encoded
open OpenTuring.Rewriting

namespace OpenTuring.Equational

open OpenTuring.Calculus.RelationEquations OpenTuring.Calculus.RelationEquations.Guarded.Templates Relation

def NumericStep (old next : Nat) : Prop :=
  ∃ eq ∈ equations, ∃ reverse position dictionary, checkTrial eq reverse position dictionary old next = true

theorem numericStep_sound {next : Nat} (s : RawTerm) (step : NumericStep s.encode next) :
    ∃ t : RawTerm, t.encode = next ∧ Derives s t := by
  obtain ⟨eq, listed, reverse, position, dictionary, accepted⟩ := step
  let values := (Dictionary.decode dictionary).capture
  let chosen := sides eq reverse
  obtain ⟨ctx, current, output⟩ := acceptMatched_sound position next s
    (chosen.1.instantiate values) (chosen.2.instantiate values) accepted
  refine ⟨ctx.fill _, output, ?_⟩
  rw [← current]
  apply OpenTuring.Rewriting.GuardedPattern.DerivesUnder.context
  have equality : Derives (eq.1.instantiate values) (eq.2.instantiate values) :=
    OpenTuring.Rewriting.GuardedPattern.DerivesUnder.instanceOf listed values (Dictionary.capture_guarded _)
  cases reverse
  · exact equality
  · exact equality.symm

def ContextStep (s t : RawTerm) : Prop :=
  ∃ eq ∈ equations, ∃ (reverse : Bool) (values : Fin 4 → RawTerm) (ctx : RawContext),
    Guarded (values 3) ∧ s = ctx.fill ((sides eq reverse).1.instantiate values) ∧
      t = ctx.fill ((sides eq reverse).2.instantiate values)

instance : Std.Symm ContextStep where
  symm _ _ h := by
    obtain ⟨eq, listed, dir, terms, ctx, safe, hs, ht⟩ := h
    refine ⟨eq, listed, !dir, terms, ctx, safe, ?_, ?_⟩ <;>
      cases dir <;> assumption

theorem ContextStep.under (ctx : RawContext) {s t : RawTerm} (h : ContextStep s t) :
    ContextStep (ctx.fill s) (ctx.fill t) := by
  obtain ⟨eq, listed, rev, σ, inner, safe, rfl, rfl⟩ := h
  exact ⟨eq, listed, rev, σ, ctx.compose inner, safe, (ctx.compose_fill _ _).symm,
    (ctx.compose_fill _ _).symm⟩

theorem Derives.chain {s t : RawTerm} (h : Derives s t) : ReflTransGen ContextStep s t := by
  induction h with
  | refl => exact .refl
  | symm _ ih => exact Std.Symm.symm _ _ ih
  | trans _ _ first second => exact first.trans second
  | instanceOf listed values safe => exact .single ⟨_, listed, false, values, .hole, safe, rfl, rfl⟩
  | context ctx _ ih => exact ih.lift ctx.fill (fun _ _ h => h.under ctx)

theorem ContextStep.numeric {s t : RawTerm} (h : ContextStep s t) :
    NumericStep s.encode t.encode := by
  obtain ⟨eq, listed, reverse, values, ctx, safe, rfl, rfl⟩ := h
  refine ⟨eq, listed, reverse, ctx.parts.1.length, (Dictionary.ofTerms values).encode, ?_⟩
  simp only [checkTrial, Dictionary.decode_encode, Dictionary.capture_ofTerms _ safe]
  apply acceptMatched_complete

/-- An accepting chain of numerical trials exists exactly when the ten
guarded equations prove the target equation. -/
theorem numeric_acceptance_iff :
    ReflTransGen NumericStep 4 1 ↔ Derives (.app 1 []) (.app 0 []) := by
  have hd : (RawTerm.app 1 []).encode = 4 := by decide +kernel
  have hj : (RawTerm.app 0 []).encode = 1 := by decide +kernel
  rw [← hd, ← hj]
  exact OpenTuring.Search.encoded_chain_iff RawTerm.encode RawTerm.encode_injective (derives := Derives) .refl (fun h k => h.trans k)
    (fun s {_} h => numericStep_sound s h) (fun h => h.chain.lift RawTerm.encode (fun _ _ edge => edge.numeric)) _ _

end OpenTuring.Equational
