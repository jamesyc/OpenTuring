module
public import OpenTuring.Theory.NF.FinitePresentation.Semantics
public import OpenTuring.Logic.Completeness

/-! External equivalence between the finite membership presentation and NF.
The sentence is preserved literally. These theorems use ordinary completeness;
they do not claim a transformation of arbitrary internal proof codes. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation
open OpenTuring.Logic.Membership

theorem complete {p : Formula} (bound : Closed p)
    (valid : ∀ (V : Type) (E : V → V → Prop), NF.SetModel E →
      ∀ env : Nat → V, eval E p env) : Theory.Derives Axiom p :=
  Theory.complete Axiom (fun _ => closed) equalityDerivations bound
    (fun V E inhabited axioms => valid V E (setModel inhabited axioms))

/-- Every closed NF theorem is a theorem of the fixed sixteen sentences. -/
theorem of_nf {p : Formula} (bound : Closed p) (proof : NF.Provable p) :
    Theory.Derives Axiom p :=
  complete bound (fun _ E model => Theory.provable_valid E model.assignmentValid proof)

theorem to_nf {p : Formula} (proof : Theory.Derives Axiom p) : NF.Provable p :=
  proof.mono (fun _ => sub_nf)

theorem derives_iff {p : Formula} (bound : Closed p) :
    Theory.Derives Axiom p ↔ NF.Provable p := ⟨to_nf,of_nf bound⟩

theorem consistent_iff : Theory.Consistent Axiom ↔ NF.Consistent := by
  exact not_congr (derives_iff (p := .bot) trivial)

end OpenTuring.Theory.NF.FinitePresentation
