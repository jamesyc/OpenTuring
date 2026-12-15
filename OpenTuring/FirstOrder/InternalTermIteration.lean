module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed
public import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-! Iteration of an internally coded unary term template.
Both the template and the iteration count range over the arithmetic model.
The recursion is the existing internally verified primitive recursion, so
the typing theorem also covers nonstandard counts and template codes. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermIteration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {L : Language} [L.Encodable] [L.LORDefinable]

noncomputable def blueprint (L : Language) [L.Encodable] [L.LORDefinable] : PR.Blueprint 2 where
  zero := .mkSigma “y template seed. y = seed”
  succ := .mkSigma “y previous count template seed.
    ∃ vector, !adjoinDef vector previous 0 ∧ !(termSubstGraph L) y vector template”

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def construction (L : Language) [L.Encodable] [L.LORDefinable] :
    PR.Construction V (blueprint L) where
  zero parameters := parameters 1
  succ parameters _ previous := termSubst L (previous ∷ 0) (parameters 0)
  zero_defined := .mk fun v => by simp [blueprint]
  succ_defined := .mk fun v => by simp [blueprint,termSubst.defined.iff]

noncomputable def iterate (L : Language) [L.Encodable] [L.LORDefinable]
    (count template seed : V) : V :=
  (construction L).result ![template,seed] count

@[simp] theorem iterate_zero (template seed : V) : iterate L 0 template seed = seed := by
  simp [iterate,construction]

@[simp] theorem iterate_succ (count template seed : V) :
    iterate L (count+1) template seed = termSubst L (iterate L count template seed ∷ 0) template := by
  simp [iterate,construction]

noncomputable def graph (L : Language) [L.Encodable] [L.LORDefinable] :
    𝚺ᴬ₁.Semisentence 4 := (blueprint L).resultDef

instance iterate_defined : 𝚺ᴬ₁-Function₃ (iterate L : V → V → V → V) via graph L := .mk fun v => by
  have same : (fun i : Fin 2 => v i.succ.succ) = ![v 2,v 3] :=
    funext (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i)
  simpa [graph,iterate,same]
    using (construction (V := V) L).result_defined_iff v

instance iterate_definable : 𝚺ᴬ₁-Function₃ (iterate L : V → V → V → V) :=
  iterate_defined.to_definable

instance iterate_definable' (Γ k) : Γᴬ_[k+1]-Function₃ (iterate L : V → V → V → V) :=
  iterate_definable.of_sigmaOne

theorem isSemiterm {scope template seed : V}
    (template_valid : IsSemiterm L 1 template) (seed_valid : IsSemiterm L scope seed)
    (count : V) : IsSemiterm L scope (iterate L count template seed) := by
  induction count using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using seed_valid
  case succ count ih =>
    rw [iterate_succ]
    have vector_valid : IsSemitermVec L 1 scope (iterate L count template seed ∷ 0) :=
      by simpa using (IsSemitermVec.nil scope).adjoin ih
    exact vector_valid.termSubst template_valid

/-- Typed presentation when the ambient binder count is standard. The
iteration count and the template itself remain arbitrary internal syntax. -/
noncomputable def typed {n : Nat} (count : V) (template : Bootstrapping.Semiterm V L 1)
    (seed : Bootstrapping.Semiterm V L n) : Bootstrapping.Semiterm V L n :=
  ⟨iterate L count template.val seed.val, isSemiterm template.isSemiterm_one seed.isSemiterm count⟩

@[simp] theorem typed_val {n : Nat} (count : V) (template : Bootstrapping.Semiterm V L 1)
    (seed : Bootstrapping.Semiterm V L n) :
    (typed count template seed).val = iterate L count template.val seed.val := rfl

@[simp] theorem typed_zero {n : Nat} (template : Bootstrapping.Semiterm V L 1)
    (seed : Bootstrapping.Semiterm V L n) : typed 0 template seed = seed :=
  Bootstrapping.Semiterm.ext _ _ (by simp)

@[simp] theorem typed_succ {n : Nat} (count : V) (template : Bootstrapping.Semiterm V L 1)
    (seed : Bootstrapping.Semiterm V L n) :
    typed (count+1) template seed = template.subst ![typed count template seed] :=
  Bootstrapping.Semiterm.ext _ _ (by simp)

end OpenTuring.FirstOrder.InternalTermIteration
