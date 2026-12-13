module
public import OpenTuring.Arithmetic.SequenceAppend
public import OpenTuring.Calculus.SevenHead.Books.Basic
public import OpenTuring.Calculus.ArithmeticProofBooks

@[expose] public section

/-! Seven-head proof books using Foundation sequences in a model of PA. -/
namespace OpenTuring.Calculus.SevenHead.Books.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticSequence


variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def sequences : Sequences V where
  zero := 0
  succ := fun n => n+1
  lt := (· < ·)
  trans := lt_trans
  noZero := fun _ => not_lt_zero
  cut i j := by
    change i < j+1 ↔ i < j ∨ i = j
    rw [lt_succ_iff_le]
    exact le_iff_lt_or_eq
  seq := Seq
  len := lh
  get := znth
  empty := ∅
  empty_ok := by simp
  empty_len := by simp
  snoc := fun b f => b ⁀' f
  snoc_ok := fun f h => h.seqCons f
  snoc_len := fun f h => h.lh_seqCons f
  snoc_old := fun f h hi => znth_append_old h f hi
  snoc_last := fun f h => znth_append_last h f
  add := (· + ·)
  add_mono := by
    intro a i j h
    simpa only [add_comm a] using add_lt_add_left h a
  left_lt := fun b h => lt_of_lt_of_le h (by simp)
  split := by
    intro i a b inside
    by_cases first : i < a
    · exact Or.inl first
    · have ge := le_of_not_gt first
      have back : a + (i-a) = i := by rw [add_comm,tsub_add_cancel_of_le ge]
      refine Or.inr ⟨i-a,?_,back.symm⟩
      rw [←back] at inside
      exact lt_of_add_lt_add_right (by simpa only [add_comm a] using inside)
  concat := by
    intro a b ha _
    obtain ⟨joined,h⟩ := appendedSequence_exists ha b
    exact ⟨joined,h.sequence,h.length,h.first,h.last⟩

theorem lineInduction {p : V → Prop} (defined : 𝚺ᴬ_[3]-Predicate[V] p) :
    LineInduction sequences p :=
  fun book step => OpenTuring.Calculus.ArithmeticProofBooks.line_induction
    (value := fun i => znth book i) (by definability) defined step

theorem proves_iff {K : Operators V} {T : Presentation V} {f : V} :
    Proves sequences K T f ↔
      ∃ book : V, Seq book ∧ (∀ i < lh book, Line sequences K T book i (znth book i)) ∧
        ∃ i < lh book, znth book i = f := by
  change (∃ book : V, (Seq book ∧ ∀ i < lh book, Line sequences K T book i (znth book i)) ∧
    ∃ i < lh book, znth book i = f) ↔ _
  simp only [and_assoc]

end OpenTuring.Calculus.SevenHead.Books.Arithmetic
