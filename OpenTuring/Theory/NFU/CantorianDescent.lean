module
public import OpenTuring.Theory.NFU.SingletonCardinals
public import OpenTuring.SetTheory.Cantorian.Basic

/-! Canonical singleton graphs descend through singleton images by a genuine
stratified graph construction. The statements also cover empty domains and
memberless urelements, without identifying those objects by extensionality.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open NF (Definable)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)
include model

/-- Every memberless object has the empty canonical singleton graph. -/
theorem stronglyCantorian_of_empty {a : V} (empty : ∀x, ¬E x a) : IsStronglyCantorian E a := by
  refine ⟨model.empty,?_⟩
  intro p
  exact ⟨fun member => False.elim (model.empty_spec p member),
    fun ⟨x,member,_⟩ => False.elim (empty x member)⟩

/-- A Cantorian witness can use the selected singleton image, since their
membership specifications coincide even for memberless image objects. -/
theorem cantorian_equinumerous {a : V} (cantorian : IsCantorian E a) :
    Equinumerous E a (model.singletons a) := by
  obtain ⟨image,imageSpec,graph,bijection⟩ := cantorian
  have same (x : V) : E x image ↔ E x (model.singletons a) :=
    (imageSpec x).trans (model.singletons_spec a x).symm
  refine ⟨graph,⟨⟨bijection.functionOn,?_,bijection.unique⟩,?_⟩⟩
  · intro x y value
    exact (same y).mp (bijection.into x y value)
  · intro y member
    exact bijection.onto y ((same y).mpr member)

/-- Strip one singleton layer from an actual internal canonical graph. -/
theorem stronglyCantorian_of_singletons {a : V}
    (strong : IsStronglyCantorian E (model.singletons a)) : IsStronglyCantorian E a := by
  obtain ⟨graph,graphSpec⟩ := strong
  let R (x y : V) : Prop := ∃sy sx, Pair E x x sx ∧ Pair E y y sy ∧ At E graph sx sy
  let types : Fin 4 → Int := Fin.cases 1 (Fin.cases 1 (Fin.cases 0 (fun _ => 0)))
  have first : Definable E types (fun args => Pair E (args 2) (args 2) (args 0)) :=
    Definable.pair 2 2 0 rfl rfl
  have second : Definable E types (fun args => Pair E (args 3) (args 3) (args 1)) :=
    Definable.pair 3 3 1 rfl rfl
  have edge : Definable E types (fun args => At E graph (args 0) (args 1)) :=
    Definable.graph_parameter 0 1 rfl graph
  have defined : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    ((first.and (second.and edge)).ex_first.ex_first.retype _
      (by intro i; cases i using Fin.cases <;> rfl)).congr (fun _ => Iff.rfl)
  have relation (x y : V) : R x y ↔ E x a ∧ Pair E x x y := by
    constructor
    · rintro ⟨sy,sx,singleX,singleY,value⟩
      obtain ⟨member,singlePair⟩ := (graphSpec.value model.pairing).mp value
      have original := (model.singletons_spec a).element singleX |>.mp member
      have same : y = sx := ((singlePair y).mp ((singleY y).mpr (.inl rfl))).elim id id
      exact ⟨original,same.symm ▸ singleX⟩
    · rintro ⟨member,singleX⟩
      refine ⟨model.singleton y,y,singleX,model.singleton_spec y,?_⟩
      apply (graphSpec.value model.pairing).mpr
      exact ⟨(model.singletons_spec a y).mpr ⟨x,member,singleX⟩,model.singleton_spec y⟩
  obtain ⟨output,_,outputSpec⟩ := model.relationGraph_exists defined
  refine ⟨output,?_⟩
  intro p
  rw [outputSpec]
  constructor
  · rintro ⟨x,y,related,pair⟩
    obtain ⟨member,single⟩ := (relation x y).mp related
    exact ⟨x,member,y,single,pair⟩
  · rintro ⟨x,member,y,single,pair⟩
    exact ⟨x,y,(relation x y).mpr ⟨member,single⟩,pair⟩

end SetModel
end OpenTuring.Theory.NFU
