module
public import OpenTuring.FirstOrder.InternalTermTemplates

/-! Apply an internal unary term template to a model-finite term vector. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermMap
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {L : Language} [L.Encodable] [L.LORDefinable]

noncomputable def blueprint (L : Language) [L.Encodable] [L.LORDefinable] : VecRec.Blueprint 1 where
  nil := .mkSigma “y template. y = 0”
  adjoin := .mkSigma “y head tail previous template.
    ∃ transformed, !(InternalTermTemplates.unaryGraph L) transformed template head ∧
    !adjoinDef y transformed previous”

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def construction (L : Language) [L.Encodable] [L.LORDefinable] :
    VecRec.Construction V (blueprint L) where
  nil _ := 0
  adjoin parameter head _ previous := InternalTermTemplates.unary L (parameter 0) head ∷ previous
  nil_defined := .mk fun v => by simp [blueprint]
  adjoin_defined := .mk fun v => by simp [blueprint,InternalTermTemplates.unary_defined.iff]

noncomputable def map (L : Language) [L.Encodable] [L.LORDefinable] (terms template : V) : V :=
  (construction L).result ![template] terms

noncomputable def graph (L : Language) [L.Encodable] [L.LORDefinable] : 𝚺ᴬ₁.Semisentence 3 :=
  (blueprint L).resultDef

instance map_defined : 𝚺ᴬ₁-Function₂ (map L : V → V → V) via graph L :=
  (construction L).result_defined

instance map_definable : 𝚺ᴬ₁-Function₂ (map L : V → V → V) := map_defined.to_definable
instance map_definable' (Γ k) : Γᴬ_[k+1]-Function₂ (map L : V → V → V) := map_definable.of_sigmaOne

@[simp] theorem map_nil (template : V) : map L 0 template = 0 := by simp [map,construction]

@[simp] theorem map_cons (head tail template : V) :
    map L (head ∷ tail) template = InternalTermTemplates.unary L template head ∷ map L tail template := by
  simp [map,construction]

@[simp] theorem length_map (terms template : V) : len (map L terms template) = len terms := by
  induction terms using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin head tail ih => simp [ih]

theorem nth_map (terms template i : V) (within : i < len terms) :
    (map L terms template).[i] = InternalTermTemplates.unary L template terms.[i] := by
  induction terms using adjoin_ISigma1.sigma1_succ_induction generalizing i
  · definability
  case nil => simp at within
  case adjoin head tail ih =>
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simp
    · simp only [map_cons,nth_adjoin_succ]
      exact ih i (by simpa using within)

theorem isSemitermVec {length scope terms template : V}
    (template_valid : IsSemiterm L 1 template) (terms_valid : IsSemitermVec L length scope terms) :
    IsSemitermVec L length scope (map L terms template) := by
  apply IsSemitermVec.iff.mpr
  refine ⟨by simpa using terms_valid.lh,?_⟩
  intro i within
  rw [nth_map _ _ i (by simpa [terms_valid.lh] using within)]
  exact InternalTermTemplates.unary_isSemiterm template_valid (terms_valid.nth within)

end OpenTuring.FirstOrder.InternalTermMap
