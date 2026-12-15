module
public import OpenTuring.Theory.NF.Definability
public import OpenTuring.Theory.NF.Cantorian
public import OpenTuring.SetTheory.Cantorian.Lifting

/-! Type-raising maps give internal graphs on singleton inputs. These are
pure-NF constructions; no Cantorian-sets axiom is imported or assumed.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Cantorian

variable {V : Type u} {E : V → V → Prop}

/-- The type rise in `f` exactly matches the singleton input, making the
Kuratowski graph stratified. -/
theorem SetModel.liftedGraph_exists (model : SetModel E) {f : V → V}
    (defined : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => f (args 0) = args 1)) (domain : V) :
    ∃ graph, LiftedGraph E domain f graph := by
  letI : Nonempty V := model.nonempty
  let types : Fin 4 → Int := Fin.cases 1 (Fin.cases 1 (Fin.cases 0 (fun _ => 3)))
  have member : Definable E types (fun args => E (args 2) domain) :=
    Definable.mem_parameter 2 domain
  have single : Definable E types (fun args => Pair E (args 2) (args 2) (args 1)) :=
    Definable.pair 2 2 1 (by decide) (by decide)
  have function := defined.rename types
    (fun i => if i = 0 then (2 : Fin 4) else 0) (by decide)
  have pair : Definable E types (fun args => OrderedPair E (args 1) (args 0) (args 3)) :=
    Definable.orderedPair 1 0 3 (by decide) (by decide)
  have quantified := (((member.and (single.and (function.and pair))).ex 1).ex 1).ex 0
  have final : Definable E (fun _ : Fin 1 => 3)
      (fun args => ∃ x, E x domain ∧ ∃ singleton,
        Pair E x x singleton ∧ OrderedPair E singleton (f x) (args 0)) := by
    apply quantified.congr
    intro args
    change (∃x, ∃singleton, ∃y, E x domain ∧ Pair E x x singleton ∧
      f x = y ∧ OrderedPair E singleton y (args 0)) ↔ _
    constructor
    · rintro ⟨x,singleton,y,member,single,same,pair⟩
      exact ⟨x,member,singleton,single,by simpa only [←same] using pair⟩
    · rintro ⟨x,member,singleton,single,pair⟩
      exact ⟨x,singleton,f x,member,single,rfl,pair⟩
  exact final.set_exists model

/-- An internal, definable type-raising bijection of a set with itself proves
that set Cantorian. This conclusion belongs already to pure NF. -/
theorem SetModel.cantorian_of_typeRaisingBijection (model : SetModel E)
    {domain : V} {f : V → V}
    (defined : Definable E (Fin.cases 0 (fun _ : Fin 1 => 1))
      (fun args => f (args 0) = args 1))
    (into : ∀ a, E a domain → E (f a) domain)
    (injective : ∀ a b, E a domain → E b domain → f a = f b → a = b)
    (onto : ∀ b, E b domain → ∃ a, E a domain ∧ f a = b) :
    IsCantorian E domain := by
  obtain ⟨image,imageSpec⟩ := model.singletonImage_exists domain
  obtain ⟨graph,graphSpec⟩ := model.liftedGraph_exists defined domain
  exact model.cantorian_of_reverseBijection imageSpec
    (graphSpec.bijection model.extensional model.pair_exists imageSpec into injective onto)

end OpenTuring.Theory.NF
