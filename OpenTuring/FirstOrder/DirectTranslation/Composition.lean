module
public import OpenTuring.FirstOrder.DirectTranslation
public import Foundation.FirstOrder.Tarski.Elementary

/-! Composition of direct interpretations. A model of the host must interpret
the intermediate theory before its guest interpretation can be used. -/
@[expose] public section
namespace OpenTuring.FirstOrder

open FFL FFL.FirstOrder
namespace DirectTemplates

variable {H G : Language} {P : DirectTemplates H G}
variable {M N : Type*} [Tarski.Structure H M] [Tarski.Structure G N]

/-- A presentation of a guest model on exactly the guarded part of a host model. -/
structure ModelReading (P : DirectTemplates H G) (M N : Type*) [Tarski.Structure H M]
    [Tarski.Structure G N] where
  embed : N ↪ M
  domain : ∀ x, P.domain.val ![x] ↔ ∃ a, embed a = x
  relation {k} (r : G.Rel k) (v : Fin k → N) :
    (P.rel r).val (embed ∘ v) ↔ Tarski.Structure.rel r v
  function {k} (f : G.Func k) (v : Fin k → N) (y : N) :
    (P.func f).val (embed y :> embed ∘ v) ↔ y = Tarski.Structure.func f v

namespace ModelReading

variable (R : ModelReading P M N)

theorem domainAt (x : N) : P.domain.val ![R.embed x] := (R.domain _).mpr ⟨x, rfl⟩

include R

theorem functionOn {k} (f : G.Func k) (v : Fin k → M) (valid : ∀ i, P.domain.val ![v i]) :
    ∃! y, P.domain.val ![y] ∧ (P.func f).val (y :> v) := by
  choose args ha using fun i => (R.domain _).mp (valid i)
  obtain rfl : R.embed ∘ args = v := funext ha
  let z := Tarski.Structure.func f args
  refine ⟨R.embed z, ⟨R.domainAt _, (R.function f args z).mpr rfl⟩, ?_⟩
  rintro y ⟨inDom, graph⟩
  obtain ⟨b, rfl⟩ := (R.domain y).mp inDom
  exact congrArg R.embed ((R.function f args b).mp graph)

theorem equalityOn [G.Eq] [Tarski.Structure.Eq G N] (x y : M)
    (hx : P.domain.val ![x]) (hy : P.domain.val ![y]) :
    (P.rel Language.Eq.eq).val ![x, y] ↔ x = y := by
  obtain ⟨a, rfl⟩ := (R.domain _).mp hx
  obtain ⟨b, rfl⟩ := (R.domain _).mp hy
  simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def] using R.relation Language.Eq.eq ![a,b]

end ModelReading
end DirectTemplates

namespace DirectTranslation

variable {H G K : Language} [H.Eq] [G.Eq] [K.Eq] {T : Theory H} [𝗘𝗤 _ ⪯ T]
    {U : Theory G} [𝗘𝗤 _ ⪯ U]
variable (outer : DirectTranslation T G) (inner : DirectTranslation U K)

/-- The induced subtype model gives the canonical reading of a direct interpretation. -/
def modelReading {M : Type*} [Tarski.Structure H M] [Nonempty M] [Tarski.Structure.Eq H M]
    [M↓[H] ⊧* T] : outer.toTemplates.ModelReading M (outer.Model M) where
  embed := ⟨Model.val, fun _ _ h => Model.val_inj_iff.mp h⟩
  domain x := ⟨fun h => ⟨⟨x,h⟩, rfl⟩, fun ⟨a,h⟩ => h ▸ a.dom⟩
  relation _ _ := Iff.rfl
  function _ _ _ := Model.func_iff.symm

section Models
variable {M : Type*} [Tarski.Structure H M] [Nonempty M] [Tarski.Structure.Eq H M] [M↓[H] ⊧* T]
    [(outer.Model M)↓[G] ⊧* U]

/-- Flatten two nested interpretations by forgetting both subtype proofs. -/
def nestedReading : (outer.toTemplates.comp inner.toTemplates).ModelReading M (inner.Model (outer.Model M)) where
  embed := ⟨fun x => x.val.val, fun _ _ h => Model.val_inj_iff.mp (Model.val_inj_iff.mp h)⟩
  domain x := by
    rw [DirectTemplates.comp, Semiformula.val_operator_and]
    constructor
    · rintro ⟨hx, hi⟩
      let a : outer.Model M := ⟨x, hx⟩
      exact ⟨⟨a, (Model.evalb_singleton_translate_iff (π := outer) (x := a)).mp hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.val.dom, (Model.evalb_singleton_translate_iff (π := outer) (x := a.val)).mpr a.dom⟩
  relation r v := Model.evalb_translate_iff (π := outer) (e := fun i => (v i).val)
  function f v y := (Model.evalb_cons_translate_iff (π := outer) (x := y.val)
    (e := fun i => (v i).val)).trans Model.func_iff.symm

end Models

/-- Compose with a proof that translated intermediate axioms are host theorems. -/
theorem comp_wellDefined (axioms : ∀ φ ∈ U, T ⊢ outer.translate φ) :
    (outer.toTemplates.comp inner.toTemplates).WellDefinedIn T := by
  constructor
  · apply Theory.Proof.complete_on_eq_models.{_,0}
    intro M _ _ _ _
    let := outer.models_intermediate (M := M) axioms
    let R := outer.nestedReading inner (M := M)
    obtain ⟨a⟩ := (inferInstance : Nonempty (inner.Model (outer.Model M)))
    simpa [models_iff] using (show ∃ x : M, (outer.toTemplates.comp inner.toTemplates).domain.val ![x] from ⟨R.embed a, R.domainAt a⟩)
  · intro k f
    apply Theory.Proof.complete_on_eq_models.{_,0}
    intro M _ _ _ _
    let := outer.models_intermediate (M := M) axioms
    simpa [models_iff, Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def] using
      (outer.nestedReading inner (M := M)).functionOn f
  · apply Theory.Proof.complete_on_eq_models.{_,0}
    intro M _ _ _ _
    let := outer.models_intermediate (M := M) axioms
    simpa [models_iff, Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def] using
      (outer.nestedReading inner (M := M)).equalityOn

def comp (axioms : ∀ φ ∈ U, T ⊢ outer.translate φ) : DirectTranslation T K :=
  ofWellDefined _ (outer.comp_wellDefined inner axioms)

/-- The exact-domain and graph laws identify the guest model up to elementary equivalence. -/
theorem models_of_reading {D : DirectTranslation T K} {M N : Type*}
    [Tarski.Structure H M] [Nonempty M] [Tarski.Structure.Eq H M] [M↓[H] ⊧* T]
    [Tarski.Structure K N] [Nonempty N] (R : D.toTemplates.ModelReading M N) (φ : Sentence K) :
    M↓[H] ⊧ D.translate φ ↔ N↓[K] ⊧ φ := by
  let point (x : N) : D.Model M := ⟨R.embed x, R.domainAt x⟩
  have bij : Function.Bijective point := by
    refine ⟨fun _ _ h => R.embed.injective (congrArg Model.val h), ?_⟩
    intro x
    obtain ⟨a, ha⟩ := (R.domain _).mp x.dom
    exact ⟨a, Model.val_inj_iff.mp ha⟩
  let e := Equiv.ofBijective point bij
  have equiv : N ≡ₑ[K] D.Model M := Tarski.Structure.ElementaryEquiv.of_equiv e
    (by
      intro k r v w h
      obtain rfl : e ∘ v = w := funext h
      exact (R.relation r v).symm)
    (by
      intro k f v w h
      obtain rfl : e ∘ v = w := funext h
      exact Model.func_iff.mpr ((R.function f v _).mpr rfl))
  exact Model.translate_iff.trans equiv.models.symm

/-- Translating by the composite templates and translating in two stages give the same truth value. -/
theorem comp_translate_iff {M : Type*} [Tarski.Structure H M] [Nonempty M]
    [Tarski.Structure.Eq H M] [M↓[H] ⊧* T] (axioms : ∀ φ ∈ U, T ⊢ outer.translate φ)
    (φ : Sentence K) : M↓[H] ⊧ (outer.comp inner axioms).translate φ ↔
      M↓[H] ⊧ outer.translate (inner.translate φ) := by
  let := outer.models_intermediate (M := M) axioms
  exact (models_of_reading (D := outer.comp inner axioms) (outer.nestedReading inner) φ).trans
    (outer.models_composeSentence inner φ).symm

/-- Identity interpretation preserves and reflects ordinary truth in each host model. -/
theorem identity_translate_iff {M : Type*} [Tarski.Structure H M] [Nonempty M]
    [Tarski.Structure.Eq H M] [M↓[H] ⊧* T] (φ : Sentence H) :
    M↓[H] ⊧ (identity H T).translate φ ↔ M↓[H] ⊧ φ := by
  apply models_of_reading (N := M)
  exact {
    embed := Function.Embedding.refl M
    domain := by simp [identity, ofWellDefined, toTemplates, DirectTemplates.identity, Semiformula.Operator.val]
    relation := by intro k r v; rfl
    function := by
      intro k f v y
      simp [identity, ofWellDefined, toTemplates, DirectTemplates.identity, Semiformula.Operator.val,
        Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def]
  }

end DirectTranslation
end OpenTuring.FirstOrder
