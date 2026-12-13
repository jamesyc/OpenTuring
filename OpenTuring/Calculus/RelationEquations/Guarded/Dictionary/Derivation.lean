module
public import OpenTuring.Calculus.RelationEquations.Guarded.Relabel

/-! Ground proofs in which one dictionary entry supplies all four captures. -/
@[expose] public section

namespace OpenTuring.Calculus.RelationEquations.Guarded.Dictionary

open OpenTuring.Rewriting Templates

inductive ProvesFrom {Word : Type u} (rules : List Equation) (fields : Word → Fin 4 → RawTerm) :
    RawTerm → RawTerm → Prop where
  | refl (t : RawTerm) : ProvesFrom rules fields t t
  | symm : ProvesFrom rules fields s t → ProvesFrom rules fields t s
  | trans : ProvesFrom rules fields r s → ProvesFrom rules fields s t → ProvesFrom rules fields r t
  | row {eq : Equation} (listed : eq ∈ rules) (w : Word) :
      ProvesFrom rules fields (eq.1.instantiate (fields w)) (eq.2.instantiate (fields w))
  | context (ctx : RawContext) : ProvesFrom rules fields s t →
      ProvesFrom rules fields (ctx.fill s) (ctx.fill t)

/-- Relabel both the rules and every entry, preserving correlations among slots. -/
theorem ProvesFrom.relabel {Word : Type u} {rules : List Equation} {fields : Word → Fin 4 → RawTerm}
    {s t} (h : ProvesFrom rules fields s t) (rename : Nat → Nat → Nat) :
    ProvesFrom (rules.map (Relabel.equation rename)) (fun w => Relabel.term rename ∘ fields w)
      (Relabel.term rename s) (Relabel.term rename t) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ lhs rhs => exact .trans lhs rhs
  | row mem w =>
    rw [Relabel.instantiate_relabel, Relabel.instantiate_relabel]
    exact .row (List.mem_map_of_mem (f := Relabel.equation rename) mem) w
  | context ctx _ ih =>
    rw [Relabel.term_fill, Relabel.term_fill]
    exact .context _ ih

/-- Independent permutations at each arity preserve and reflect dictionary proofs. -/
theorem relabel_iff {Word : Type u} (perm : Nat → Equiv.Perm Nat)
    (rules : List Equation) (fields : Word → Fin 4 → RawTerm) (s t : RawTerm) :
    ProvesFrom (rules.map (Relabel.equation fun a => perm a))
      (fun w => Relabel.term (fun a => perm a) ∘ fields w)
      (Relabel.term (fun a => perm a) s) (Relabel.term (fun a => perm a) t) ↔
      ProvesFrom rules fields s t := by
  let back := fun a => (perm a).symm.toFun
  have inverse : ∀ a k, back a (perm a k) = k := fun a k => (perm a).symm_apply_apply k
  have rules_back : Relabel.equation back ∘ Relabel.equation (fun a => perm a) = id := by
    funext ⟨l,r⟩
    simp [Relabel.equation, Relabel.pattern_inverse inverse]
  refine ⟨fun h => ?_, fun h => h.relabel _⟩
  simpa only [List.map_map, rules_back, List.map_id, Function.comp_def, Relabel.term_inverse inverse]
    using h.relabel back

end OpenTuring.Calculus.RelationEquations.Guarded.Dictionary
