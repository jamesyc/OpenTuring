module
public import OpenTuring.FirstOrder.InternalBooleanEvaluation.Laws
public import Foundation.FirstOrder.Arithmetic.HFS.Basic

/-! The actual finite set of atomic keys read by a coded formula or sequent.
The recursor works on internally finite syntax; no external list of atoms is
required. Quantifiers retain the support of their bodies for totality. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalBooleanEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

noncomputable def supportBlueprint (keyGraph : 𝚺ᴬ₁.Semisentence 4)
    (singleGraph : 𝚺ᴬ₀.Semisentence 2) (joinGraph : 𝚺ᴬ₀.Semisentence 3)
    (lookupGraph : 𝚺ᴬ₁.Semisentence 3) :
    UformulaRec1.Blueprint where
  rel := .mkSigma “y parameter k r ts. ∃ key, !keyGraph key k r ts ∧ !singleGraph y key”
  nrel := .mkSigma “y parameter k r ts. ∃ key, !keyGraph key k r ts ∧ !singleGraph y key”
  verum := .mkSigma “y parameter. y = 0”
  falsum := .mkSigma “y parameter. y = 0”
  and := .mkSigma “y parameter p q left right. !joinGraph y left right”
  or := .mkSigma “y parameter p q left right. !joinGraph y left right”
  all := .mkSigma “y parameter p result. !lookupGraph y result 0”
  exs := .mkSigma “y parameter p result. !lookupGraph y result 0”

noncomputable def supportConstruction (graph : 𝚺ᴬ₁.Semisentence 4)
    (key : V → V → V → V) (defined : 𝚺ᴬ₁-Function₃ key via graph)
    (singleGraph : 𝚺ᴬ₀.Semisentence 2) (joinGraph : 𝚺ᴬ₀.Semisentence 3)
    (lookupGraph : 𝚺ᴬ₁.Semisentence 3)
    (singleDefined : 𝚺ᴬ₀-Function₁ (fun x : V => ({x} : V)) via singleGraph)
    (joinDefined : 𝚺ᴬ₀-Function₂ (fun x y : V => x ∪ y) via joinGraph)
    (lookupDefined : 𝚺ᴬ₁-Function₂ (fun x y : V => x.[y]) via lookupGraph) :
    UformulaRec1.Construction V (supportBlueprint graph singleGraph joinGraph lookupGraph) where
  rel _ k r ts := {key k r ts}
  nrel _ k r ts := {key k r ts}
  verum _ := ∅
  falsum _ := ∅
  and _ _ _ left right := left ∪ right
  or _ _ _ left right := left ∪ right
  all _ _ result := result.[0]
  exs _ _ result := result.[0]
  rel_defined := .mk fun v => by simp [supportBlueprint,defined.iff,singleDefined.iff]
  nrel_defined := .mk fun v => by simp [supportBlueprint,defined.iff,singleDefined.iff]
  verum_defined := .mk fun v => by simp [supportBlueprint,emptyset_def]
  falsum_defined := .mk fun v => by simp [supportBlueprint,emptyset_def]
  and_defined := .mk fun v => by simp [supportBlueprint,joinDefined.iff]
  or_defined := .mk fun v => by simp [supportBlueprint,joinDefined.iff]
  all_defined := .mk fun v => by simp [supportBlueprint,lookupDefined.iff]
  exs_defined := .mk fun v => by simp [supportBlueprint,lookupDefined.iff]

namespace AtomicKey
variable (a : AtomicKey L V)

noncomputable def supportConstructionOf := supportConstruction a.graph a.key a.defined
  expDef unionDef nthDef (.mk fun v => by simp [singleton_def]) union_defined nth_defined

noncomputable def support (formula : V) : V :=
  a.supportConstructionOf.result L 0 formula

noncomputable def supportGraph : 𝚺ᴬ₁.Semisentence 2 :=
  ((supportBlueprint a.graph expDef unionDef nthDef).result L).rew (Rew.subst ![#0,‘0’,#1])

instance support_defined : 𝚺ᴬ₁-Function₁ a.support via a.supportGraph := .mk fun v => by
  simpa [supportGraph,support,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using (a.supportConstructionOf.result_defined (L := L)).defined ![v 0,0,v 1]

instance support_definable : 𝚺ᴬ₁-Function₁ a.support := (support_defined a).to_definable
instance support_definable' (Γ n) : Γᴬ_[n+1]-Function₁ a.support :=
  (support_definable a).of_sigmaOne

theorem support_rel {k r ts : V} (hr : L.IsRel k r) (ht : IsUTermVec L k ts) :
    a.support (^rel k r ts) = {a.key k r ts} := by simp [support,supportConstructionOf,supportConstruction,hr,ht]
theorem support_nrel {k r ts : V} (hr : L.IsRel k r) (ht : IsUTermVec L k ts) :
    a.support (^nrel k r ts) = {a.key k r ts} := by simp [support,supportConstructionOf,supportConstruction,hr,ht]
@[simp] theorem support_verum : a.support (^⊤ : V) = ∅ := by simp [support,supportConstructionOf,supportConstruction]
@[simp] theorem support_falsum : a.support (^⊥ : V) = ∅ := by simp [support,supportConstructionOf,supportConstruction]
theorem support_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    a.support (p ^⋏ q) = a.support p ∪ a.support q := by simp [support,supportConstructionOf,supportConstruction,hp,hq]
theorem support_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    a.support (p ^⋎ q) = a.support p ∪ a.support q := by simp [support,supportConstructionOf,supportConstruction,hp,hq]
theorem support_all {p : V} (hp : IsUFormula L p) :
    a.support (^∀ p) = a.support p := by simp [support,supportConstructionOf,supportConstruction,hp]
theorem support_exs {p : V} (hp : IsUFormula L p) :
    a.support (^∃ p) = a.support p := by simp [support,supportConstructionOf,supportConstruction,hp]

theorem support_neg {p : V} : IsUFormula L p → a.support (neg L p) = a.support p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r ts hr ht; simp [hr,ht,a.support_rel,a.support_nrel]
  · intro k r ts hr ht; simp [hr,ht,a.support_rel,a.support_nrel]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp,hq,a.support_and,a.support_or,ihp,ihq]
  · intro p q hp hq ihp ihq; simp [hp,hq,a.support_and,a.support_or,ihp,ihq]
  · intro p hp ih; simp [hp,a.support_all,a.support_exs,ih]
  · intro p hp ih; simp [hp,a.support_all,a.support_exs,ih]

noncomputable def sequentSupport (sequent : V) : V := ⋃ʰᶠ (hfsImage a.support sequent)

theorem mem_sequentSupport {key sequent : V} :
    key ∈ a.sequentSupport sequent ↔ ∃ p ∈ sequent, key ∈ a.support p := by
  simp only [sequentSupport,mem_sUnion_iff,mem_hfsImage_iff]
  constructor
  · rintro ⟨_,⟨p,member,rfl⟩,inside⟩
    exact ⟨p,member,inside⟩
  · rintro ⟨p,member,inside⟩
    exact ⟨a.support p,⟨p,member,rfl⟩,inside⟩

theorem support_subset_sequentSupport {p sequent : V} (member : p ∈ sequent) :
    a.support p ⊆ a.sequentSupport sequent :=
  fun _ inside => a.mem_sequentSupport.mpr ⟨p,member,inside⟩

end AtomicKey
end OpenTuring.FirstOrder.InternalBooleanEvaluation
