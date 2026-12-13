module
public import OpenTuring.FirstOrder.DirectTranslation.Composition
public import OpenTuring.Arithmetic.Interpretation.DomainSemantics
@[expose] public section

namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.FirstOrder

variable {Host : Language}

/-- Use direct arithmetic templates at every marker. Guard every candidate output:
a direct interpretation specifies its function graphs only on its own domain. -/
def ofDirect (P : DirectTemplates Host ℒₒᵣ) : Interp Host where
  mark := ⊤
  dom := “e x. %P.domain x”
  eq := “e y x. %P.domain y ∧ %(P.rel .eq) y x”
  lt := “e x y. %(P.rel .lt) x y”
  zero := “e y. %P.domain y ∧ %(P.func .zero) y”
  one := “e y. %P.domain y ∧ %(P.func .one) y”
  add := “e x y z. %P.domain z ∧ %(P.func .add) z x y”
  mul := “e x y z. %P.domain z ∧ %(P.func .mul) z x y”

variable {P : DirectTemplates Host ℒₒᵣ} {W A : Type*}
    [Tarski.Structure Host W] [ORingStructure A] (R : P.ModelReading W A) (e : W)

theorem ofDirect_domain (x : W) : W ⊧/![e, x] (ofDirect P).dom ↔ P.domain.val ![x] := by
  simp [ofDirect]

/-- Each point of a direct model has one representative in the marked arithmetic domain. -/
noncomputable def directPoints : A ≃ DomainAt (ofDirect P) e :=
  let point (a : A) : DomainAt (ofDirect P) e := ⟨R.embed a, (ofDirect_domain e _).mpr (R.domainAt a)⟩
  Equiv.ofBijective point ⟨fun _ _ h => R.embed.injective (congrArg Subtype.val h), fun x => by
    obtain ⟨a, ha⟩ := (R.domain _).mp ((ofDirect_domain e _).mp x.property)
    exact ⟨a, Subtype.ext ha⟩⟩

private theorem direct_represents (y : W) (a : A) :
    Represents (directPoints R e).symm y a ↔ y = R.embed a := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact congrArg Subtype.val ((directPoints R e).symm_apply_eq.mp hx)
  · rintro rfl
    exact ⟨directPoints R e a, rfl, Equiv.symm_apply_apply _ _⟩

private theorem guard_iff (graph : W → Prop) (a : A) (y : W)
    (reads : ∀ b, graph (R.embed b) ↔ b = a) :
    P.domain.val ![y] ∧ graph y ↔ y = R.embed a := by
  constructor
  · rintro ⟨inDom, valid⟩
    obtain ⟨b, rfl⟩ := (R.domain _).mp inDom
    exact congrArg R.embed ((reads b).mp valid)
  · rintro rfl
    exact ⟨R.domainAt _, (reads a).mpr rfl⟩

@[simp] theorem directPoints_val (a : A) : (directPoints R e a).val = R.embed a := rfl

private theorem function_output {k} (f : Language.ORing.Func k) (args : Fin k → A) (out : W) :
    P.domain.val ![out] ∧ (P.func f).val (out :> R.embed ∘ args) ↔
      Represents (directPoints R e).symm out (Tarski.Structure.func (L := ℒₒᵣ) f args) :=
  (guard_iff R (fun z => (P.func f).val (z :> R.embed ∘ args)) _ out (R.function f args)).trans (direct_represents R e _ _).symm

theorem domainReads_of_direct : DomainReads (ofDirect P) e (directPoints R e).symm where
  surj := (directPoints R e).symm.surjective
  eq y x := by
    obtain ⟨a, rfl⟩ := (directPoints R e).surjective x
    rw [Equiv.symm_apply_apply, direct_represents]
    have law := guard_iff R (fun z => (P.rel .eq).val ![z, R.embed a]) a y (fun b => by
      simpa [Arithmetic.standardModel, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
        using! R.relation Language.ORing.Rel.eq ![b,a])
    simpa [ofDirect, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using! law
  lt x y := by
    obtain ⟨a, rfl⟩ := (directPoints R e).surjective x
    obtain ⟨b, rfl⟩ := (directPoints R e).surjective y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simpa [ofDirect, directPoints_val, Equiv.symm_apply_apply, Arithmetic.standardModel, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! R.relation Language.ORing.Rel.lt ![a,b]
  zero y := by
    simpa [ofDirect, directPoints_val, Equiv.symm_apply_apply, Arithmetic.standardModel, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! function_output R e .zero ![] y
  one y := by
    simpa [ofDirect, directPoints_val, Equiv.symm_apply_apply, Arithmetic.standardModel, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! function_output R e .one ![] y
  add x y z := by
    obtain ⟨a, rfl⟩ := (directPoints R e).surjective x
    obtain ⟨b, rfl⟩ := (directPoints R e).surjective y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simpa [ofDirect, directPoints_val, Equiv.symm_apply_apply, Arithmetic.standardModel, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! function_output R e .add ![a,b] z
  mul x y z := by
    obtain ⟨a, rfl⟩ := (directPoints R e).surjective x
    obtain ⟨b, rfl⟩ := (directPoints R e).surjective y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simpa [ofDirect, directPoints_val, Equiv.symm_apply_apply, Arithmetic.standardModel, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! function_output R e .mul ![a,b] z

end OpenTuring.Arithmetic.Interpretation
