module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankParameters
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankTruth

@[expose] public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure

/-- The rank segment has finite-successor room above each of its
parameters. Neither Replacement in the segment nor external
well-foundedness of its ambient ZF model is required. -/
structure Stage (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] where
  height : Ordinal V
  closed : OpenTuring.SetTheory.Rank.SuccClosed height
  names : Domain (fun a b : V => a ∈ b) (cumulativeLevel height.val)
  conditions : Domain (fun a b : V => a ∈ b) (cumulativeLevel height.val)
  order : Domain (fun a b : V => a ∈ b) (cumulativeLevel height.val)
  namesTransitive : IsTransitive names.val
  trans : ∀ a ∈ conditions.val, ∀ b ∈ conditions.val, ∀ c ∈ conditions.val,
    Refines order.val a b → Refines order.val b c → Refines order.val a c
  generic : GroundGeneric conditions.val (Refines order.val)
  refl : ∀ p ∈ conditions.val, Refines order.val p p

namespace Stage
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (C : Stage V)

abbrev Point := Domain (fun a b : V => a ∈ b) (cumulativeLevel C.height.val)
abbrev Name := Domain (fun a b : V => a ∈ b) C.names.val
abbrev Extension := GenericExtension C.trans C.generic C.refl
noncomputable abbrev images : C.Extension := (genericNameModel C.trans C.generic C.refl).val (C.names.val ×ˢ C.conditions.val)
abbrev Value := Domain (fun a b : C.Extension => a ∈ b) C.images

def includeName (a : C.Name) : C.Point :=
  ⟨a.val,(OpenTuring.SetTheory.Rank.level_transitive C.height).transitive _ C.names.property _ a.property⟩

noncomputable def certificates : C.Point :=
  ⟨certificatePool C.names.val C.conditions.val,pool_in_limit C.height C.closed C.names.property C.conditions.property⟩

noncomputable abbrev eval (a : C.Name) : C.Value := poolValue C.trans C.generic C.refl a

end Stage

variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A partial elementary map of the actual ground rank structures,
carrying the forcing parameters and sending generic conditions into
the second filter. The rank structures may have different heights. -/
structure StageEmbedding (C : Stage V) (D : Stage W) where
  map : C.Point → D.Point
  elementary : ∀ {n : Nat} (φ : Formula n) (v : Fin n → C.Point),
    φ.eval (domainMem (cumulativeLevel C.height.val)) v ↔
      φ.eval (domainMem (cumulativeLevel D.height.val)) (map ∘ v)
  names : map C.names = D.names
  conditions : map C.conditions = D.conditions
  order : map C.order = D.order
  generic : ∀ p : C.Point, C.generic.holds p.val → D.generic.holds (map p).val

namespace StageEmbedding
variable {C : Stage V} {D : Stage W} (J : StageEmbedding C D)

theorem map_mem (a b : C.Point) : a.val ∈ b.val ↔ (J.map a).val ∈ (J.map b).val :=
  J.elementary (.mem 0 1 : Formula 2) ![a,b]

def mapName (a : C.Name) : D.Name :=
  ⟨(J.map (C.includeName a)).val, J.names ▸ (J.map_mem (C.includeName a) C.names).mp a.property⟩

private theorem evalb {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → C.Point) :
    φ.Evalb v ↔ φ.Evalb (J.map ∘ v) := by
  have left := lower_eval φ id Empty.elim v
  have right := lower_eval φ id Empty.elim (J.map ∘ v)
  have relC : (fun x y : C.Point => x ∈ y) = domainMem (cumulativeLevel C.height.val) := rfl
  have relD : (fun x y : D.Point => x ∈ y) = domainMem (cumulativeLevel D.height.val) := rfl
  have mid := J.elementary (lower φ id Empty.elim) v
  exact (by simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1,relC] using left :
    (lower φ id Empty.elim).eval (domainMem (cumulativeLevel C.height.val)) v ↔ φ.Evalb v).symm.trans
    (mid.trans (by simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1,relD] using right))

theorem map_certificates : J.map C.certificates = D.certificates := by
  have source := (pool_in_stage_iff (OpenTuring.SetTheory.Rank.level_transitive C.height) C.certificates C.names C.conditions
    C.certificates.property).mpr rfl
  have sent := (J.evalb poolDef _).mp source
  have args : J.map ∘ (![C.certificates,C.names,C.conditions] : Fin 3 → C.Point) = ![J.map C.certificates,D.names,D.conditions] := by
    simp [J.names,J.conditions]
  rw [args] at sent
  exact Subtype.ext ((pool_in_stage_iff (OpenTuring.SetTheory.Rank.level_transitive D.height) _ D.names D.conditions D.certificates.property).mp sent)

private theorem map_holds {n : Nat} (φ : Formula n) (v : Fin n → C.Name) (p : C.Point) :
    Holds C.names.val C.conditions.val C.order.val p.val φ (Subtype.val ∘ v) ↔
      Holds D.names.val D.conditions.val D.order.val (J.map p).val φ (Subtype.val ∘ J.mapName ∘ v) := by
  let args := C.names :> C.certificates :> C.conditions :> C.order :> p :> (C.includeName ∘ v)
  have source := InverseReflection.bounded_set_absolute (OpenTuring.SetTheory.Rank.level_transitive C.height) (translate_bounded φ) args
  have target := InverseReflection.bounded_set_absolute (OpenTuring.SetTheory.Rank.level_transitive D.height) (translate_bounded φ) (J.map ∘ args)
  have transferred := source.symm.trans ((J.evalb (translate φ) args).trans target)
  simp only [args,Matrix.comp_vecCons'',J.names,J.map_certificates,J.conditions,J.order] at transferred
  simpa only [Holds,Stage.certificates,Stage.includeName,mapName,Function.comp_def] using transferred

private theorem forward {n : Nat} (φ : Formula n) (v : Fin n → C.Name) :
    φ.eval (domainMem C.images) (C.eval ∘ v) →
    φ.eval (domainMem D.images) (D.eval ∘ J.mapName ∘ v) := by
  intro h
  obtain ⟨p,hp,forced⟩ := (pool_truth C.namesTransitive C.trans C.generic C.refl φ v).mp h
  let t : C.Point := ⟨p,(OpenTuring.SetTheory.Rank.level_transitive C.height).transitive _ C.conditions.property _ (C.generic.condition p hp)⟩
  exact (pool_truth D.namesTransitive D.trans D.generic D.refl φ (J.mapName ∘ v)).mpr
    ⟨(J.map t).val,J.generic t hp,(J.map_holds φ v t).mp forced⟩

/-- Lifting a partial stage embedding commutes with evaluation on
every bounded name, and preserves every standard finite formula on
the corresponding sets of values. -/
theorem lift : ∃ J' : C.Value → D.Value,
    (∀ a : C.Name, J' (C.eval a) = D.eval (J.mapName a)) ∧
    ∀ {n : Nat} (φ : Formula n) (v : Fin n → C.Value),
      φ.eval (domainMem C.images) v ↔ φ.eval (domainMem D.images) (J' ∘ v) := by
  choose rep reads using poolValue_surjective (S := C.names.val) C.trans C.generic C.refl
  let L (z : C.Value) := D.eval (J.mapName (rep z))
  have atName (a : C.Name) : L (C.eval a) = D.eval (J.mapName a) :=
    J.forward (.eq 0 1 : Formula 2) ![rep (C.eval a),a] (reads _)
  refine ⟨L,atName,fun {n} φ v => ?_⟩
  have law (ψ : Formula n) : ψ.eval (domainMem C.images) v → ψ.eval (domainMem D.images) (L ∘ v) := by
    have eq : C.eval ∘ rep ∘ v = v := funext fun i => reads (v i)
    intro h
    exact J.forward ψ (rep ∘ v) (eq.symm ▸ h)
  refine ⟨law φ,fun h => ?_⟩
  by_contra fails
  exact (Formula.eval_negation _ _ _).mp (law φ.negation ((Formula.eval_negation _ _ _).mpr fails)) h

end StageEmbedding
end OpenTuring.SetTheory.Forcing.RankForcing
