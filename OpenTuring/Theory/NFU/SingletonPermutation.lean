module
public import OpenTuring.Theory.NFU.CardinalOperations

/-! The mutually inverse class maps encoded by an internal bijection from a
set to its singleton image. Their unshifted graphs are not assumed to be sets.
The exact type-lowering and type-raising graph definitions are proved from
the given internal bijection and a definable retraction to its nonempty domain.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)

variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]

structure SingletonPermutation (model : SetModel S E) where
  domain : V
  graph : V
  bijection : Bijection E domain (model.singletons domain) graph
  point : V
  point_mem : E point domain

namespace SingletonPermutation
variable {model : SetModel S E} (perm : SingletonPermutation model)

noncomputable def retract (x : V) : V := by
  classical
  exact if E x perm.domain then x else perm.point

theorem retract_mem (x : V) : E (perm.retract x) perm.domain := by
  classical
  by_cases member : E x perm.domain <;> simp [retract,member,perm.point_mem]

theorem retract_of_mem {x : V} (member : E x perm.domain) : perm.retract x = x := by
  classical
  simp [retract,member]

theorem forward_exists (x : V) :
    ∃y, E y perm.domain ∧ At E perm.graph (perm.retract x) (model.singleton y) := by
  obtain ⟨z,value,_⟩ := perm.bijection.functionOn.1 _ (perm.retract_mem x)
  obtain ⟨y,member,single⟩ := (model.singletons_spec perm.domain z).mp (perm.bijection.into _ _ value)
  have same := model.pair_unique single (model.singleton_spec y)
  exact ⟨y,member,same ▸ value⟩

noncomputable def forward (x : V) : V := (perm.forward_exists x).choose

theorem forward_mem (x : V) : E (perm.forward x) perm.domain :=
  (perm.forward_exists x).choose_spec.1

theorem forward_value (x : V) :
    At E perm.graph (perm.retract x) (model.singleton (perm.forward x)) :=
  (perm.forward_exists x).choose_spec.2

theorem backward_exists (x : V) :
    ∃y, E y perm.domain ∧ At E perm.graph y (model.singleton (perm.retract x)) :=
  perm.bijection.onto _ ((model.singletons_spec perm.domain _).mpr
    ⟨perm.retract x,perm.retract_mem x,model.singleton_spec _⟩)

noncomputable def backward (x : V) : V := (perm.backward_exists x).choose

theorem backward_mem (x : V) : E (perm.backward x) perm.domain :=
  (perm.backward_exists x).choose_spec.1

theorem backward_value (x : V) :
    At E perm.graph (perm.backward x) (model.singleton (perm.retract x)) :=
  (perm.backward_exists x).choose_spec.2

theorem backward_forward {x : V} (member : E x perm.domain) :
    perm.backward (perm.forward x) = x := by
  have back := perm.backward_value (perm.forward x)
  rw [perm.retract_of_mem (perm.forward_mem x)] at back
  have forward := perm.forward_value x
  rw [perm.retract_of_mem member] at forward
  exact perm.bijection.unique _ _ _ back forward

theorem forward_backward {x : V} (member : E x perm.domain) :
    perm.forward (perm.backward x) = x := by
  have forward := perm.forward_value (perm.backward x)
  rw [perm.retract_of_mem (perm.backward_mem x)] at forward
  have back := perm.backward_value x
  rw [perm.retract_of_mem member] at back
  exact model.singleton_injective (perm.bijection.toInjection.value_unique forward back)

theorem retract_defined {n : Nat} {types : Fin n → Int} (x r : Fin n)
    (same : types x = types r) :
    Definable E types (fun args => perm.retract (args x) = args r) := by
  classical
  have member : Definable E types (fun args => E (args x) perm.domain) :=
    Definable.mem_parameter x perm.domain
  have yes := member.and (Definable.eq x r same)
  have no := member.not.and (Definable.eq_parameter r perm.point)
  apply (yes.or no).congr
  intro args
  by_cases h : E (args x) perm.domain <;> simp [retract,h,eq_comm]

/-- The forward map lowers relative type by one. Its range is always in the
selected domain because its input is first retracted there. -/
theorem forward_defined : Definable E (Fin.cases 1 (fun _ : Fin 1 => 0))
    (fun args => perm.forward (args 0) = args 1) := by
  let types : Fin 4 → Int := Fin.cases 1 (Fin.cases 1 (Fin.cases 1 (fun _ => 0)))
  have retraction : Definable E types (fun args => perm.retract (args 2) = args 0) :=
    perm.retract_defined 2 0 rfl
  have single : Definable E types (fun args => Pair E (args 3) (args 3) (args 1)) :=
    Definable.pair 3 3 1 rfl rfl
  have edge : Definable E types (fun args => At E perm.graph (args 0) (args 1)) :=
    Definable.graph_parameter 0 1 rfl perm.graph
  apply ((retraction.and (single.and edge)).ex_first.ex_first).congr
  intro args
  change (∃z r, perm.retract (args 0) = r ∧ Pair E (args 1) (args 1) z ∧
    At E perm.graph r z) ↔ perm.forward (args 0) = args 1
  constructor
  · rintro ⟨z,r,same,single,value⟩
    have zEq := model.pair_unique single (model.singleton_spec (args 1))
    rw [←same,zEq] at value
    exact model.singleton_injective (perm.bijection.toInjection.value_unique (perm.forward_value _) value)
  · intro same
    refine ⟨model.singleton (args 1),perm.retract (args 0),rfl,model.singleton_spec _,?_⟩
    rw [←same]
    exact perm.forward_value _

/-- The inverse map raises relative type by one, again with a specified domain
retraction. The graph definition is the reverse edge of the same bijection. -/
theorem backward_defined : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
    (fun args => perm.backward (args 0) = args 1) := by
  let types : Fin 4 → Int := Fin.cases 0 (Fin.cases 1 (Fin.cases 0 (fun _ => 1)))
  have retraction : Definable E types (fun args => perm.retract (args 2) = args 0) :=
    perm.retract_defined 2 0 rfl
  have single : Definable E types (fun args => Pair E (args 0) (args 0) (args 1)) :=
    Definable.pair 0 0 1 rfl rfl
  have edge : Definable E types (fun args => At E perm.graph (args 3) (args 1)) :=
    Definable.graph_parameter 3 1 rfl perm.graph
  apply ((retraction.and (single.and edge)).ex_first.ex_first).congr
  intro args
  change (∃z r, perm.retract (args 0) = r ∧ Pair E r r z ∧ At E perm.graph (args 1) z) ↔
    perm.backward (args 0) = args 1
  constructor
  · rintro ⟨z,r,same,single,value⟩
    rw [←same] at single
    have zEq := model.pair_unique single (model.singleton_spec (perm.retract (args 0)))
    rw [zEq] at value
    exact perm.bijection.unique _ _ _ (perm.backward_value _) value
  · intro same
    refine ⟨model.singleton (perm.retract (args 0)),perm.retract (args 0),rfl,
      model.singleton_spec _,?_⟩
    rw [←same]
    exact perm.backward_value _

end SingletonPermutation
end OpenTuring.Theory.NFU
