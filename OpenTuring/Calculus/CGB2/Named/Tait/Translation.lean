module
public import OpenTuring.Calculus.CGB2.Named.Tait.Atoms
public import Foundation.FirstOrder.SetTheory.Basic.Misc
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Tait
open OpenTuring.ClassicalProof.Named
open OpenTuring.Internal OpenTuring.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def termName {n : Nat} (labels : Fin n → Nat) :
    ClosedSemiterm ℒₛₑₜ n → Nat
  | .bvar i => labels i
  | .fvar i => nomatch i
  | .func f _ => nomatch f

noncomputable def atomName {n k : Nat} (labels : Fin n → Nat)
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → ClosedSemiterm ℒₛₑₜ n) : FOFormula :=
  match k,r,v with
  | 2,.eq,v => equality (termName labels (v 0)) (termName labels (v 1))
  | 2,.mem,v => membership (termName labels (v 0)) (termName labels (v 1))

/-- A standard AST for exactly the positive and negative translations used
by the internal Tait compiler. The three reserved labels occur only in atoms. -/
noncomputable def translate : {n : Nat} → (Fin n → Nat) → Nat →
    Semisentence ℒₛₑₜ n → FOFormula × FOFormula
  | _,_,_,.verum => (.not .bot,.not (.not .bot))
  | _,_,_,.falsum => (.not (.not .bot),.not .bot)
  | _,labels,_,.rel r v => (atomName labels r v,.not (atomName labels r v))
  | _,labels,_,.nrel r v => (.not (atomName labels r v),atomName labels r v)
  | _,labels,d,.and p q =>
    let both := .and (translate labels d p).1 (translate labels d q).1
    (both,.not both)
  | _,labels,d,.or p q =>
    let neither := .and (translate labels d p).2 (translate labels d q).2
    (.not neither,neither)
  | _,labels,d,.all p =>
    let body := .all (xlab 0 d) (translate (xlab 0 d :> labels) (d+1) p).1
    (body,.not body)
  | _,labels,d,.exs p =>
    let body := .all (xlab 0 d) (translate (xlab 0 d :> labels) (d+1) p).2
    (.not body,body)

noncomputable def sentence (θ : Sentence ℒₛₑₜ) : FOFormula := (translate Fin.elim0 0 θ).1
noncomputable def source (θ : Sentence ℒₛₑₜ) : OpenTuring.Calculus.CGB2.Primitive.Formula := primitive (sentence θ)
noncomputable def named (θ : Sentence ℒₛₑₜ) : FOFormula := OpenTuring.Calculus.CGB2.Named.named (source θ)

private theorem term_range {n : Nat} (labels : Fin n → Nat) (t : ClosedSemiterm ℒₛₑₜ n) :
    ∃ i, termName labels t = labels i := by
  cases t with
  | bvar i => exact ⟨i,rfl⟩
  | fvar i => exact nomatch i
  | func f _ => exact nomatch f

private theorem term_notRes {n : Nat} {labels : Fin n → Nat}
    (h : ∀ i, NotRes (labels i)) (t : ClosedSemiterm ℒₛₑₜ n) : NotRes (termName labels t) := by
  obtain ⟨i,hi⟩ := term_range labels t
  rw [hi]; exact h i

private theorem atom_supported {n k : Nat} {labels : Fin n → Nat}
    (h : ∀ i, NotRes (labels i)) (r : (ℒₛₑₜ).Rel k) (v : Fin k → ClosedSemiterm ℒₛₑₜ n) :
    Supported (atomName labels r v) := by
  match k,r with
  | 2,.eq => exact supported_equality (term_notRes h (v 0)).1 (term_notRes h (v 1)).1
  | 2,.mem => exact supported_membership (term_notRes h (v 0)) (term_notRes h (v 1))

private theorem supported_cons {n : Nat} {labels : Fin n → Nat}
    (h : ∀ i, NotRes (labels i)) (d : Nat) :
    ∀ i, NotRes ((xlab 0 d :> labels) i) :=
  Fin.cases (notRes_xlab 0 d) h

/-- Both polarities use only pure, separated membership atoms. -/
theorem translate_supported {n : Nat} (θ : Semisentence ℒₛₑₜ n)
    (labels : Fin n → Nat) (d : Nat) (h : ∀ i, NotRes (labels i)) :
    Supported (translate labels d θ).1 ∧ Supported (translate labels d θ).2 := by
  induction θ using Semiformula.rec' generalizing d with
  | hverum | hfalsum => trivial
  | hrel r v => exact ⟨atom_supported h r v,atom_supported h r v,trivial⟩
  | hnrel r v => exact ⟨⟨atom_supported h r v,trivial⟩,atom_supported h r v⟩
  | hand p q hp hq =>
    have a := hp labels d h
    have b := hq labels d h
    exact ⟨⟨⟨a.1,b.1,trivial⟩,trivial⟩,⟨⟨a.1,b.1,trivial⟩,trivial⟩,trivial⟩
  | hor p q hp hq =>
    have a := hp labels d h
    have b := hq labels d h
    exact ⟨⟨⟨⟨a.2,b.2,trivial⟩,trivial⟩,trivial⟩,⟨a.2,b.2,trivial⟩,trivial⟩
  | hall p hp =>
    have a := hp _ (d+1) (supported_cons h d)
    exact ⟨a.1,a.1,trivial⟩
  | hexs p hp =>
    have a := hp _ (d+1) (supported_cons h d)
    exact ⟨⟨a.2,trivial⟩,a.2⟩

theorem sentence_supported (θ : Sentence ℒₛₑₜ) : Supported (sentence θ) :=
  (translate_supported θ Fin.elim0 0 (fun i => Fin.elim0 i)).1

private def Only {n : Nat} (labels : Fin n → Nat) (p : FOFormula) : Prop :=
  ∀ x, p.hasFree x = true → ∃ i, x = labels i

private theorem Only.not {n : Nat} {labels : Fin n → Nat} {p : FOFormula} (h : Only labels p) :
    Only labels p.not := by
  simpa only [Only,FOFormula.not,FOFormula.hasFree,Bool.or_false] using h

private theorem Only.and {n : Nat} {labels : Fin n → Nat} {p q : FOFormula}
    (hp : Only labels p) (hq : Only labels q) : Only labels (.and p q) := by
  intro x free
  simp only [FOFormula.hasFree,Bool.or_false,Bool.or_eq_true] at free
  exact free.elim (hp x) (hq x)

private theorem Only.all {n : Nat} {labels : Fin n → Nat} {a : Nat} {p : FOFormula}
    (h : Only (a :> labels) p) : Only labels (.all a p) := by
  intro x free
  simp only [FOFormula.hasFree,Bool.and_eq_true,Bool.not_eq_true',natEq_eq_false] at free
  obtain ⟨i,hi⟩ := h x free.2
  cases i using Fin.cases with
  | zero => exact (free.1 hi).elim
  | succ i => exact ⟨i,hi⟩

private theorem atom_only {n k : Nat} (labels : Fin n → Nat)
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → ClosedSemiterm ℒₛₑₜ n) : Only labels (atomName labels r v) := by
  intro x free
  match k,r with
  | 2,.eq =>
    rcases equality_free free with h | h
    · obtain ⟨i,hi⟩ := term_range labels (v 0); exact ⟨i,h.trans hi⟩
    · obtain ⟨i,hi⟩ := term_range labels (v 1); exact ⟨i,h.trans hi⟩
  | 2,.mem =>
    rcases membership_free free with h | h
    · obtain ⟨i,hi⟩ := term_range labels (v 0); exact ⟨i,h.trans hi⟩
    · obtain ⟨i,hi⟩ := term_range labels (v 1); exact ⟨i,h.trans hi⟩

private theorem translate_only {n : Nat} (θ : Semisentence ℒₛₑₜ n)
    (labels : Fin n → Nat) (d : Nat) :
    Only labels (translate labels d θ).1 ∧ Only labels (translate labels d θ).2 := by
  induction θ using Semiformula.rec' generalizing d with
  | hverum | hfalsum => constructor <;> intro x h <;> simp [translate,FOFormula.hasFree] at h
  | hrel r v => exact ⟨atom_only labels r v,(atom_only labels r v).not⟩
  | hnrel r v => exact ⟨(atom_only labels r v).not,atom_only labels r v⟩
  | hand p q hp hq =>
    have a := (hp labels d).1.and (hq labels d).1
    exact ⟨a,a.not⟩
  | hor p q hp hq =>
    have a := (hp labels d).2.and (hq labels d).2
    exact ⟨a.not,a⟩
  | hall p hp =>
    have a := (hp (xlab 0 d :> labels) (d+1)).1.all
    exact ⟨a,a.not⟩
  | hexs p hp =>
    have a := (hp (xlab 0 d :> labels) (d+1)).2.all
    exact ⟨a.not,a⟩

theorem named_closed (θ : Sentence ℒₛₑₜ) (x : Nat) : (named θ).hasFree x = false := by
  rw [named,source,primitive_free (sentence_supported θ)]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,_⟩ := (translate_only θ Fin.elim0 0).1 x h
  exact Fin.elim0 i

end OpenTuring.Calculus.CGB2.Named.Tait
