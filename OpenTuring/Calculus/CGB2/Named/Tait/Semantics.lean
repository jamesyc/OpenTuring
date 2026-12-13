module
public import OpenTuring.Calculus.CGB2.Named.Tait.Translation
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Tait
open OpenTuring.ClassicalProof.Named
open OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.Calculus.CGB2.Semantics OpenTuring.Calculus.CGB2.Primitive
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Bound labels already allocated strictly before the current depth. -/
private def Earlier {n : Nat} (labels : Fin n → Nat) (d : Nat) : Prop :=
  ∀ i, ∃ k < d, labels i = xlab 0 k

private theorem Earlier.step {n : Nat} {labels : Fin n → Nat} {d : Nat}
    (h : Earlier labels d) : Earlier (xlab 0 d :> labels) (d+1) := by
  refine Fin.cases ⟨d,Nat.lt_succ_self d,rfl⟩ ?_
  intro i
  obtain ⟨k,hk,hi⟩ := h i
  exact ⟨k,Nat.lt_trans hk (Nat.lt_succ_self d),hi⟩

private theorem Earlier.notRes {n : Nat} {labels : Fin n → Nat} {d : Nat}
    (h : Earlier labels d) (i : Fin n) : NotRes (labels i) := by
  obtain ⟨k,_,hi⟩ := h i
  rw [hi]; exact notRes_xlab 0 k

private theorem Earlier.fresh {n : Nat} {labels : Fin n → Nat} {d : Nat}
    (h : Earlier labels d) (i : Fin n) : labels i ≠ xlab 0 d := by
  obtain ⟨k,hk,hi⟩ := h i
  rw [hi]
  intro equal
  exact (Nat.ne_of_lt hk) (xlab_inj.mp equal).2

section Model
variable {V : Type*} [SetStructure V]
local notation "E" => (fun x y : V => x ∈ y)

private theorem term_value {n : Nat} (labels : Fin n → Nat) (s : Nat → V)
    (t : ClosedSemiterm ℒₛₑₜ n) : s (termName labels t) = t.val (s ∘ labels) Empty.elim := by
  cases t with
  | bvar i => rfl
  | fvar i => exact nomatch i
  | func f _ => exact nomatch f

private theorem term_reserved {n : Nat} {labels : Fin n → Nat} {d : Nat}
    (h : Earlier labels d) (t : ClosedSemiterm ℒₛₑₜ n) : NotRes (termName labels t) := by
  cases t with
  | bvar i => exact h.notRes i
  | fvar i => exact nomatch i
  | func f _ => exact nomatch f

private theorem atom_meaning (ext : Extensional E) {n k : Nat}
    {labels : Fin n → Nat} {d : Nat} (h : Earlier labels d)
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → ClosedSemiterm ℒₛₑₜ n) (s : Nat → V) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval E (atomName labels r v) s ↔
      Semiformula.EvalAux (standardStructure V) Empty.elim (s ∘ labels) (.rel r v) := by
  match k,r with
  | 2,.eq =>
    rw [atomName,equality_meaning ext (term_reserved h (v 0)).1 (term_reserved h (v 1)).1]
    simp only [term_value]
    rfl
  | 2,.mem =>
    rw [atomName,membership_meaning ext (term_reserved h (v 0)) (term_reserved h (v 1))]
    simp only [term_value]
    rfl

omit [SetStructure V] in
private theorem update_labels {n : Nat} {labels : Fin n → Nat} {d : Nat}
    (h : Earlier labels d) (s : Nat → V) (v : V) :
    OpenTuring.Store.set s (xlab 0 d) v ∘ (xlab 0 d :> labels) = v :> (s ∘ labels) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [OpenTuring.Store.set,Function.comp_apply]
  | succ i => simp [OpenTuring.Store.set,Function.comp_apply,h.fresh i]

/-- The named AST implements both Tait polarities in every extensional model. -/
private theorem translate_meaning (ext : Extensional E) {n : Nat} (θ : Semisentence ℒₛₑₜ n)
    (labels : Fin n → Nat) (d : Nat) (h : Earlier labels d) (s : Nat → V) :
    (OpenTuring.Calculus.CGB2.Named.Semantics.eval E (translate labels d θ).1 s ↔ Semiformula.EvalAux (standardStructure V) Empty.elim (s ∘ labels) θ) ∧
    (OpenTuring.Calculus.CGB2.Named.Semantics.eval E (translate labels d θ).2 s ↔ ¬Semiformula.EvalAux (standardStructure V) Empty.elim (s ∘ labels) θ) := by
  classical
  induction θ using Semiformula.rec' generalizing d s with
  | hverum | hfalsum => simp [translate,OpenTuring.Calculus.CGB2.Named.Semantics.eval,Semiformula.EvalAux]
  | hrel r v =>
    have a := atom_meaning ext h r v s
    exact ⟨a,not_congr a⟩
  | hnrel r v =>
    have a := atom_meaning ext h r v s
    constructor
    · simpa only [translate,OpenTuring.Calculus.CGB2.Named.Semantics.eval_not,Semiformula.EvalAux] using not_congr a
    · simpa only [translate,Semiformula.EvalAux,not_not] using a
  | hand p q hp hq =>
    have a := hp labels d h s
    have b := hq labels d h s
    simp [translate,OpenTuring.Calculus.CGB2.Named.Semantics.eval,Semiformula.EvalAux,a.1,b.1]
  | hor p q hp hq =>
    have a := hp labels d h s
    have b := hq labels d h s
    simp [translate,OpenTuring.Calculus.CGB2.Named.Semantics.eval,Semiformula.EvalAux,a.2,b.2,imp_iff_not_or]
  | hall p hp =>
    have body (v : V) := (hp (xlab 0 d :> labels) (d+1) h.step (OpenTuring.Store.set s (xlab 0 d) v)).1
    have eqv : OpenTuring.Calculus.CGB2.Named.Semantics.eval E (.all (xlab 0 d) (translate (xlab 0 d :> labels) (d+1) p).1) s ↔
        Semiformula.EvalAux (standardStructure V) Empty.elim (s ∘ labels) (.all p) := by
      change (∀ v, _) ↔ ∀ v, _
      apply forall_congr'
      intro v
      simpa only [update_labels h] using body v
    exact ⟨eqv,not_congr eqv⟩
  | hexs p hp =>
    have body (v : V) := (hp (xlab 0 d :> labels) (d+1) h.step (OpenTuring.Store.set s (xlab 0 d) v)).2
    have eqv : OpenTuring.Calculus.CGB2.Named.Semantics.eval E (.all (xlab 0 d) (translate (xlab 0 d :> labels) (d+1) p).2) s ↔
        ¬Semiformula.EvalAux (standardStructure V) Empty.elim (s ∘ labels) (.exs p) := by
      change (∀ v, _) ↔ ¬∃ v, _
      rw [not_exists]
      apply forall_congr'
      intro v
      simpa only [update_labels h] using body v
    constructor
    · change (¬OpenTuring.Calculus.CGB2.Named.Semantics.eval E (.all (xlab 0 d) (translate (xlab 0 d :> labels) (d+1) p).2) s) ↔ _
      simpa only [Semiformula.EvalAux,not_not] using not_congr eqv
    · exact eqv

/-- Standard sentence semantics agree with the literal native translation. -/
theorem named_meaning [Nonempty V] (ext : Extensional E) (θ : Sentence ℒₛₑₜ) (s : Nat → V) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval E (named θ) s ↔ V↓[ℒₛₑₜ] ⊧ θ := by
  rw [named,source,primitive_meaning E (sentence_supported θ)]
  have meaning := (translate_meaning ext θ Fin.elim0 0 (fun i => Fin.elim0 i) s).1
  change OpenTuring.Calculus.CGB2.Named.Semantics.eval E (sentence θ) s ↔
    Semiformula.EvalAux (standardStructure V) Empty.elim ![] θ
  simpa only [sentence,Matrix.empty_eq] using meaning

end Model
end OpenTuring.Calculus.CGB2.Named.Tait
