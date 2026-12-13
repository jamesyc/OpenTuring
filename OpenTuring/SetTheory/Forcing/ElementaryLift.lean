module
public import OpenTuring.SetTheory.Classes.Coded.MapOperations
public import OpenTuring.SetTheory.Forcing.QuotientModel
public import OpenTuring.SetTheory.Forcing.CheckNames

/-! Elementary lifts of self-embeddings through ground-model generics. -/
public section

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula Elementary)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (j : V → V) (elementary : Elementary (· ∈ ·) j) (fixedQ : j Q = Q) (fixedOrder : j order = order)
variable (master : ∀ p, G.holds p → G.holds (j p))

/-- If a ground embedding preserves the order and sends the generic
filter into itself, it acts on quotient values by acting on their names. -/
@[expose] def genericLift : GenericExtension trans G refl → GenericExtension trans G refl :=
  Quotient.lift (fun a => Quotient.mk _ (j a)) (by
    intro a b eq
    obtain ⟨p,hp,forced⟩ := (nameSetoid_rel_iff trans G refl a b).mp eq
    have mapped : ForcesEqual (j Q) (j order) (j p) (j a) (j b) :=
      (SetTheoryMap.relation elementary forcesEqual_defines ![Q,order,p,a,b]).mp forced
    rw [fixedQ,fixedOrder] at mapped
    exact Quotient.sound ((nameSetoid_rel_iff trans G refl (j a) (j b)).mpr ⟨j p,master p hp,mapped⟩))

theorem genericLift_mk (a : V) :
    genericLift trans G refl j elementary fixedQ fixedOrder master (Quotient.mk _ a) = Quotient.mk _ (j a) := rfl

/-- The lifted map extends the original map on canonical check names. -/
theorem genericLift_check {one : V} (fixedTop : j one = one) (x : V) :
    genericLift trans G refl j elementary fixedQ fixedOrder master (check trans G refl one x) =
      check trans G refl one (j x) := by
  have old := (checkName_iff one x _).mp rfl
  have mapped : Checks (j one) (j x) (j (checkName one x)) :=
    (SetTheoryMap.relation elementary checks_defines ![one,x,checkName one x]).mp old
  rw [fixedTop] at mapped
  exact (genericLift_mk trans G refl j elementary fixedQ fixedOrder master _).trans
    (congrArg (Quotient.mk (nameSetoid trans G refl)) ((checkName_iff one (j x) _).mpr mapped))

/-- The entire forcing language is ground definable. Applying the ground
embedding to a condition forcing a formula therefore transfers that formula
to the images of its parameters in the generic extension. -/
theorem genericLift_elementary : Elementary (· ∈ ·) (genericLift trans G refl j elementary fixedQ fixedOrder master) := by
  classical
  let M := GenericExtension trans G refl
  let val : V → M := Quotient.mk _
  let L := genericLift trans G refl j elementary fixedQ fixedOrder master
  have forward {n : Nat} (φ : Formula n) (env : Fin n → M) :
      φ.eval (· ∈ ·) env → φ.eval (· ∈ ·) (L ∘ env) := by
    choose names named using (fun i => (Quotient.mk_surjective : Function.Surjective val) (env i))
    have args : val ∘ names = env := funext named
    have sent : val ∘ (j ∘ names) = L ∘ env := by
      rw [← args]
      funext i
      exact (genericLift_mk trans G refl j elementary fixedQ fixedOrder master (names i)).symm
    intro holds
    obtain ⟨p,hp,forced⟩ := (name_quotient_truth trans G refl φ names).mp (args.symm ▸ holds)
    have raw := (SetTheoryMap.preserves elementary (nameLanguage.translate φ) (Q :> order :> p :> names)).mp forced
    have vector : j ∘ (Q :> order :> p :> names) = Q :> order :> j p :> (j ∘ names) := by
      funext i
      cases i using Fin.cases with
      | zero => exact fixedQ
      | succ i => cases i using Fin.cases with
        | zero => exact fixedOrder
        | succ i => cases i using Fin.cases <;> rfl
    rw [vector] at raw
    have inImage := (name_quotient_truth trans G refl φ (j ∘ names)).mpr ⟨j p,master p hp,raw⟩
    exact sent ▸ inImage
  intro n φ env
  refine ⟨forward φ env,fun holds => ?_⟩
  by_contra falseAt
  exact (Formula.eval_negation _ _ _).mp (forward φ.negation env ((Formula.eval_negation _ _ _).mpr falseAt)) holds

end OpenTuring.SetTheory.Forcing
