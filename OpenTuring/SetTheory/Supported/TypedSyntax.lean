module
public import OpenTuring.SetTheory.Supported.TypedSemantics
public import OpenTuring.Logic.Membership.Foundation.Sorted

/-! Model-independent first-order syntax for fixed typed formulas. The
finite chain, its type family, and its decoder data are explicit parameters;
the same formula is used in every host model. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.Logic.Membership.Foundation

def typedDomainDef : SetTheorySemisentence 4 :=
  f“x pool types level. x ∈ !typeAtDef pool types level”

def typedMembershipDef : SetTheorySemisentence 6 :=
  “x y pool books decoders level. ∃ extension,
    !objectExtensionDef extension pool books decoders y level ∧ x ∈ extension”

def typedTemplates (height : Nat) : SortedTemplates (Fin height) (height + 4) where
  domain sort := (Rew.embSubsts
    ![#0, #1, #2, #(sort.succ.succ.succ.succ.succ)]) ▹ typedDomainDef
  membership sort := (Rew.embSubsts
    ![#0, #1, #2, #4, #5, #(sort.succ.succ.succ.succ.succ.succ)]) ▹ typedMembershipDef

def typedParameters {V : Type} {height : Nat} (pool types books decoders : V)
    (levels : Fin height → V) : Fin (height + 4) → V := pool :> types :> books :> decoders :> levels

def TypedFormula.formulaDef {height n : Nat} {sorts : Fin n → Fin height}
    (formula : TypedFormula sorts) : SetTheorySemisentence ((height + 4) + n) :=
  (typedTemplates height).translate (fun i => #(i.castAdd n)) formula
    (fun i => #(i.natAdd (height + 4)))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem typedDomain_defines : Defined
    (fun v : Fin 4 → V => v 0 ∈ typeAt (v 1) (v 2) (v 3)) typedDomainDef :=
  .mk fun v => by simp [typedDomainDef, typeAt_defines.iff]

theorem typedMembership_defines : Defined
    (fun v : Fin 6 → V => v 0 ∈ objectExtension (v 2) (v 3) (v 4) (v 1) (v 5)) typedMembershipDef :=
  .mk fun v => by simp [typedMembershipDef, objectExtension_defines.iff]

theorem typedTemplates_domain {height : Nat} (sort : Fin height)
    (pool types books decoders x : V) (levels : Fin height → V) :
    ((typedTemplates height).domain sort).Evalb (x :> typedParameters pool types books decoders levels) ↔
      x ∈ typeAt pool types (levels sort) := by
  simp [typedTemplates, typedParameters, typedDomain_defines.iff, Matrix.comp_vecCons'']

theorem typedTemplates_membership {height : Nat} (sort : Fin height)
    (pool types books decoders x y : V) (levels : Fin height → V) :
    ((typedTemplates height).membership sort).Evalb (x :> y :> typedParameters pool types books decoders levels) ↔
      x ∈ objectExtension pool books decoders y (levels sort) := by
  simp [typedTemplates, typedParameters, typedMembership_defines.iff, Matrix.comp_vecCons'']

theorem TypedFormula.translate_eval {height n m : Nat} {sorts : Fin n → Fin height}
    (formula : TypedFormula sorts) {ξ : Type} (parameters : Fin (height + 4) → SetTheorySemiterm ξ m)
    (env : Fin n → SetTheorySemiterm ξ m) (bound : Fin m → V) (free : ξ → V)
    {pool types books decoders : V} {levels : Fin height → V}
    (metadata : Semiterm.val bound free ∘ parameters = typedParameters pool types books decoders levels) :
    ((typedTemplates height).translate parameters formula env).Eval bound free ↔
      formula.Holds pool types books decoders levels (Semiterm.val bound free ∘ env) := by
  rw [SortedTemplates.translate_eval, metadata]
  have domains : (fun sort x => ((typedTemplates height).domain sort).Evalb
      (x :> typedParameters pool types books decoders levels)) =
      (fun sort x => x ∈ typeAt pool types (levels sort)) :=
    funext fun sort => funext fun x => propext (typedTemplates_domain sort pool types books decoders x levels)
  have members : (fun sort x y => ((typedTemplates height).membership sort).Evalb
      (x :> y :> typedParameters pool types books decoders levels)) =
      (fun sort x y => x ∈ objectExtension pool books decoders y (levels sort)) :=
    funext fun sort => funext fun x => funext fun y =>
      propext (typedTemplates_membership sort pool types books decoders x y levels)
  rw [domains, members]
  rfl

theorem TypedFormula.formulaDef_eval {height n : Nat} {sorts : Fin n → Fin height}
    (formula : TypedFormula sorts) (pool types books decoders : V) (levels : Fin height → V)
    (env : Fin n → V) :
    formula.formulaDef.Evalb (Fin.append (typedParameters pool types books decoders levels) env) ↔
      formula.Holds pool types books decoders levels env := by
  have metadata : Semiterm.val (Fin.append (typedParameters pool types books decoders levels) env) Empty.elim ∘
      (fun i : Fin (height + 4) => (#(i.castAdd n) : SetTheorySemiterm Empty ((height + 4) + n))) =
      typedParameters pool types books decoders levels := by
    funext i
    simp
  simpa only [formulaDef, Semiterm.val_bvar, Function.comp_def, Fin.append_right] using
    formula.translate_eval (fun i => #(i.castAdd n)) (fun i => #(i.natAdd (height + 4)))
      (Fin.append (typedParameters pool types books decoders levels) env) Empty.elim metadata

theorem TypedFormula.predicate_defined {height n : Nat} {sorts : Fin n → Fin height}
    {candidate : Fin height} (formula : TypedFormula (Fin.cases candidate sorts))
    (pool types books decoders : V) (levels : Fin height → V) (parameters : Fin n → V) :
    ℒₛₑₜ-predicate[V] (fun x => formula.Holds pool types books decoders levels (x :> parameters)) := by
  let metadata : Fin (height + 4) → SetTheorySemiterm V 1 :=
    fun i => &(typedParameters pool types books decoders levels i)
  let inputs : Fin (n + 1) → SetTheorySemiterm V 1 := #0 :> fun i => &(parameters i)
  refine ⟨(typedTemplates height).translate metadata formula inputs, fun v => ?_⟩
  have values : Semiterm.val v id ∘ metadata = typedParameters pool types books decoders levels := rfl
  have arguments : Semiterm.val v id ∘ inputs = v 0 :> parameters := by
    funext i
    cases i using Fin.cases <;> rfl
  exact (formula.translate_eval metadata inputs v id values).trans (arguments ▸ Iff.rfl)

end OpenTuring.SetTheory.Supported
