module
public import OpenTuring.Theory.NF.PA

/-! Arithmetic semantics on the ambient membership carrier, with quantifiers
restricted to the actual internal natural-number domain. The equivalence to
arithmetic semantics on that subtype is proved structurally. This layer does
not assume induction for arithmetic formulas.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic

namespace NaturalSystem
variable {V : Type u} {E : V → V → Prop}
variable (natural : NaturalSystem E) (model : SetModel E)

@[instance_reducible]
noncomputable def ambientPAStructure : PAStructure V where
  zero := natural.zero
  succ := natural.succ
  add := natural.add model
  mul := natural.mul model

noncomputable def termValue (env : Nat → V) (t : PATerm) : V :=
  @PATerm.evalIn V (natural.ambientPAStructure model) env t

/-- Quantifiers are guarded by membership in the constructed natural domain. -/
def Guarded : PAFormula → (Nat → V) → Prop
  | .bot, _ => False
  | .eq a b, env => natural.termValue model env a = natural.termValue model env b
  | .and p q, env => Guarded p env ∧ Guarded q env
  | .or p q, env => Guarded p env ∨ Guarded q env
  | .imp p q, env => Guarded p env → Guarded q env
  | .all x p, env => ∀a, E a natural.domain → Guarded p (Function.update env x a)
  | .ex x p, env => ∃a, E a natural.domain ∧ Guarded p (Function.update env x a)

/-- The subtype operations have exactly the ambient arithmetic values. -/
theorem termValue_subtype (env : Nat → natural.Carrier) (t : PATerm) :
    natural.termValue model (fun i => (env i).val) t =
    (@PATerm.evalIn natural.Carrier (natural.paStructure model) env t).val := by
  induction t with
  | var i | zero => rfl
  | succ t ih =>
    change natural.succ (natural.termValue model _ t) = natural.succ _
    exact congrArg natural.succ ih
  | add a b ha hb =>
    change natural.add model (natural.termValue model _ a) (natural.termValue model _ b) = _
    rw [ha,hb]
    rfl
  | mul a b ha hb =>
    change natural.mul model (natural.termValue model _ a) (natural.termValue model _ b) = _
    rw [ha,hb]
    rfl

theorem subtype_update_values (env : Nat → natural.Carrier) (x : Nat) (a : natural.Carrier) :
    (fun i => (Function.update env x a i).val) =
      Function.update (fun i => (env i).val) x a.val := by
  funext i
  by_cases same : i = x
  · subst i
    simp
  · simp [same]

/-- The guarded reading is exactly the ordinary named-formula reading in the
internal natural subtype, including all quantifier alternations. -/
theorem guarded_subtype (p : PAFormula) (env : Nat → natural.Carrier) :
    natural.Guarded model p (fun i => (env i).val) ↔
      @PAFormula.HoldsIn natural.Carrier (natural.paStructure model) env p := by
  induction p generalizing env with
  | bot => rfl
  | eq a b =>
    change natural.termValue model _ a = natural.termValue model _ b ↔ _
    rw [natural.termValue_subtype model,natural.termValue_subtype model]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | and p q hp hq => exact and_congr (hp env) (hq env)
  | or p q hp hq => exact or_congr (hp env) (hq env)
  | imp p q hp hq => exact imp_congr (hp env) (hq env)
  | all x p ih =>
    constructor
    · intro every a
      have value := ih (Function.update env x a)
      rw [natural.subtype_update_values] at value
      exact value.mp (every a.val a.property)
    · intro every a member
      have value := ih (Function.update env x ⟨a,member⟩)
      rw [natural.subtype_update_values] at value
      exact value.mpr (every ⟨a,member⟩)
  | ex x p ih =>
    constructor
    · rintro ⟨a,member,property⟩
      refine ⟨⟨a,member⟩,?_⟩
      have value := ih (Function.update env x ⟨a,member⟩)
      rw [natural.subtype_update_values] at value
      exact value.mp property
    · rintro ⟨a,property⟩
      refine ⟨a.val,a.property,?_⟩
      have value := ih (Function.update env x a)
      rw [natural.subtype_update_values] at value
      exact value.mpr property

end NaturalSystem
end OpenTuring.Theory.NF
