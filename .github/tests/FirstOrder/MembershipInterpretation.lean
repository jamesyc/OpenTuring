module
import OpenTuring.FirstOrder.MembershipInterpretation

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipInterpretation

-- Two parameters use the same translation and proof as zero or one parameter.
example {M N : Type*} [SetStructure M] [SetStructure N] {D : Description 2}
    {parameters : Fin 2 → M} {projection : M → N} (reads : Semantics D parameters projection)
    {n : Nat} (p : SetTheorySemisentence n) (env : Fin n → M)
    (inside : ∀ i, M ⊧/(env i :> parameters) D.dom) :
    (translate D p).Evalb (Fin.append env parameters) ↔ p.Evalb (projection ∘ env) := by
  simpa only [Semiformula.Evalb, Function.comp_def, Empty.eq_elim] using
    eval_translate reads p env Empty.elim inside (fun x => nomatch x)

-- Interpreted equality may identify distinct ambient points.
example : letI : SetStructure Bool := ⟨fun _ _ => False⟩
    letI : SetStructure Unit := ⟨fun _ _ => False⟩
    Semantics (⟨“x p q. ⊤”, “x y p q. ⊥”, “x y p q. ⊤”⟩ : Description 2)
      ![false, true] (fun _ : Bool => ()) := by
  let : SetStructure Bool := ⟨fun _ _ => False⟩
  let : SetStructure Unit := ⟨fun _ _ => False⟩
  change Semantics (⟨“x p q. ⊤”, “x y p q. ⊥”, “x y p q. ⊤”⟩ : Description 2)
    ![false, true] (fun _ : Bool => ())
  refine { surj := ?_, mem := ?_, eq := ?_ }
  · intro y
    exact ⟨false, trivial, Subsingleton.elim _ _⟩
  · intro x y _ _
    rfl
  · intro x y _ _
    exact ⟨fun _ => rfl, fun _ => trivial⟩
