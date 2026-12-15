module

public import OpenTuring.Arithmetic.Model.Iteration.FixedPoint
public import OpenTuring.Arithmetic.Model.PA.CantorBounds
public import OpenTuring.FirstOrder.Definability.Conditionals

/-! Internally finite plans for Cantor-coded command words. The number of
stack cells added by an emit instruction is a client-supplied definable
function. Plan traversal stops at an empty stack or at the zero word; the
latter is then drained by a client's zero-command execution theorem. -/

@[expose] public section
namespace OpenTuring.Search.ProofCommands.ModelPlans

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration

variable {A : Type} [L_arith.Structure A]

noncomputable def unread (word : A) : A := sndC A (sndC A word)
noncomputable def code (height word : A) : A := pairC A height word

open Classical in
noncomputable def heightAfter (gain : A → A) (height word : A) : A :=
  if fstC A word = zeroA A ∨ fstC A word = ofNatA A 1 then subA A height (ofNatA A 1)
  else addA A height (gain (subA A (subA A (fstC A word) (ofNatA A 1)) (ofNatA A 1)))

def Stopped (state : A) : Prop := fstC A state = zeroA A ∨ sndC A state = zeroA A

open Classical in
noncomputable def next (gain : A → A) (state : A) : A :=
  if Stopped state then state
  else code (heightAfter gain (fstC A state) (sndC A state)) (unread (sndC A state))

noncomputable def Finish (gain : A → A) (height word rest : A) : Prop :=
  ∃ length finalHeight, Iterates (next gain) length (code height word) (code finalHeight rest) ∧
    (finalHeight = zeroA A ∨ rest = zeroA A)

variable (hPA : A ⊨ PA)
include hPA

theorem unread_defined : DefinableFun1 A unread :=
  (pa_definableFun1_sndC hPA).comp (pa_definableFun1_sndC hPA)

theorem unread_le (word : A) : leA A (unread word) word :=
  pa_le_trans hPA (pa_sndC_le hPA (sndC A word)) (pa_sndC_le hPA word)

theorem unread_lt {word : A} (nonzero : word ≠ zeroA A) : ltA A (unread word) word := by
  let : Fact (A ⊨ PA) := ⟨hPA⟩
  let x : OrderedCarrier A := ⟨word⟩
  let u := OrderedCarrier.Cantor.right (OrderedCarrier.Cantor.right x)
  change u < x
  have double : u+u ≤ OrderedCarrier.Cantor.right x := by
    simpa only [two_mul] using OrderedCarrier.Cantor.twice_unpairRight_le
      (OrderedCarrier.Cantor.right x)
  have bound : OrderedCarrier.Cantor.right x ≤ x := pa_sndC_le hPA word
  by_cases zero : u = 0
  · rw [zero]
    exact (pos_iff_ne_zero).mpr (fun same => nonzero (congrArg OrderedCarrier.raw same))
  · exact lt_of_lt_of_le (lt_add_of_pos_right u (pos_iff_ne_zero.mpr zero))
      (le_trans double bound)

theorem heightAfter_defined {gain : A → A} (dg : DefinableFun1 A gain) :
    DefinableFun2 A (heightAfter gain) := by
  classical
  have tag := (pa_definableFun1_fstC hPA).comp (FiniteDefinableFunction.proj (1 : Fin 2))
  have rank := (pa_definableFun2_sub hPA).app₂
    ((pa_definableFun2_sub hPA).app₂ tag (.const (ofNatA A 1))) (.const (ofNatA A 1))
  exact FiniteDefinableFunction.conditional
    ((tag.eq (.const (zeroA A))).or (tag.eq (.const (ofNatA A 1))))
    ((pa_definableFun2_sub hPA).app₂ (.proj 0) (.const (ofNatA A 1)))
    (definable_add.app₂ (.proj 0) (FiniteDefinableFunction.comp dg rank))

theorem stopped_defined : Definable1 A Stopped :=
  ((pa_definableFun1_fstC hPA).eq (.const (zeroA A))).or
    ((pa_definableFun1_sndC hPA).eq (.const (zeroA A)))

theorem next_defined {gain : A → A} (dg : DefinableFun1 A gain) : DefinableFun1 A (next gain) := by
  classical
  exact FiniteDefinableFunction.conditional (stopped_defined hPA) (.proj 0)
    ((pa_definableFun2_pairC hPA).app₂
      ((heightAfter_defined hPA dg).app₂ (pa_definableFun1_fstC hPA) (pa_definableFun1_sndC hPA))
      ((unread_defined hPA).comp (pa_definableFun1_sndC hPA)))

theorem finish_defined {gain : A → A} (dg : DefinableFun1 A gain) {k : Nat}
    {height word rest : (Fin k → A) → A}
    (dh : FiniteDefinableFunction L_arith A height)
    (dw : FiniteDefinableFunction L_arith A word)
    (dr : FiniteDefinableFunction L_arith A rest) :
    FiniteDefinable L_arith A (fun xs => Finish gain (height xs) (word xs) (rest xs)) := by
  have core : FiniteDefinable L_arith A (fun xs : Fin 3 → A => Finish gain (xs 0) (xs 1) (xs 2)) := by
    apply FiniteDefinable.ex
    apply FiniteDefinable.ex
    exact (Iteration.defined hPA (next_defined hPA dg) (.proj 3)
      ((pa_definableFun2_pairC hPA).app₂ (.proj 0) (.proj 1))
      ((pa_definableFun2_pairC hPA).app₂ (.proj 4) (.proj 2))).and
        (((FiniteDefinableFunction.proj 4).eq (.const (zeroA A))).or
          ((FiniteDefinableFunction.proj 2).eq (.const (zeroA A))))
  exact core.app (fs := ![height, word, rest])
    (Fin.cases dh (Fin.cases dw (Fin.cases dr (fun i => i.elim0))))

theorem next_stopped {gain : A → A} {height word : A}
    (stopped : height = zeroA A ∨ word = zeroA A) :
    next gain (code height word) = code height word := by
  classical
  simp only [next, Stopped, code, pa_fstC_pairC hPA, pa_sndC_pairC hPA, stopped, ite_true]

theorem next_running (gain : A → A) {height word : A}
    (heightNe : height ≠ zeroA A) (wordNe : word ≠ zeroA A) :
    next gain (code height word) = code (heightAfter gain height word) (unread word) := by
  classical
  simp only [next, Stopped, code, pa_fstC_pairC hPA, pa_sndC_pairC hPA,
    heightNe, wordNe, or_self, ite_false]

theorem finish_stopped (gain : A → A) {height word : A}
    (stopped : height = zeroA A ∨ word = zeroA A) : Finish gain height word word :=
  ⟨zeroA A, height, Iteration.zero hPA _, stopped⟩

theorem finish_total {gain : A → A} (dg : DefinableFun1 A gain) (height word : A) :
    ∃ rest, Finish gain height word rest := by
  have dp : Definable1 A (fun word => ∀ height, ∃ rest, Finish gain height word rest) := by
    apply FiniteDefinable.all
    apply FiniteDefinable.ex
    exact finish_defined hPA dg (.proj 1) (.proj 0) (.proj 2)
  have total : ∀ word, ∀ height, ∃ rest, Finish gain height word rest := by
    refine pa_strong_induction hPA dp ?_
    intro word ih height
    by_cases wordNe : word = zeroA A
    · exact ⟨word, finish_stopped hPA gain (Or.inr wordNe)⟩
    by_cases heightNe : height = zeroA A
    · exact ⟨word, finish_stopped hPA gain (Or.inl heightNe)⟩
    obtain ⟨rest, length, finalHeight, trace, stopped⟩ :=
      ih (unread word) (unread_lt hPA wordNe) (heightAfter gain height word)
    refine ⟨rest, succA A length, finalHeight, ?_, stopped⟩
    apply Iteration.prepend hPA
    rwa [next_running hPA gain heightNe wordNe]
  exact total word height

theorem finish_unique {gain : A → A} (dg : DefinableFun1 A gain)
    {height word first last : A}
    (before : Finish gain height word first) (after : Finish gain height word last) : first = last := by
  obtain ⟨n, h, before, stopped₁⟩ := before
  obtain ⟨m, k, after, stopped₂⟩ := after
  have same := Iteration.fixed_unique hPA (next_defined hPA dg) before after
    (next_stopped hPA stopped₁) (next_stopped hPA stopped₂)
  simpa only [code, pa_sndC_pairC hPA] using congrArg (sndC A) same

noncomputable def remainder {gain : A → A} (dg : DefinableFun1 A gain) (height word : A) : A :=
  Classical.choose (finish_total hPA dg height word)

theorem remainder_spec {gain : A → A} (dg : DefinableFun1 A gain) (height word : A) :
    Finish gain height word (remainder hPA dg height word) :=
  Classical.choose_spec (finish_total hPA dg height word)

theorem remainder_iff {gain : A → A} (dg : DefinableFun1 A gain) (height word rest : A) :
    remainder hPA dg height word = rest ↔ Finish gain height word rest := by
  constructor
  · rintro rfl
    exact remainder_spec hPA dg height word
  · exact finish_unique hPA dg (remainder_spec hPA dg height word)

theorem remainder_defined {gain : A → A} (dg : DefinableFun1 A gain) :
    DefinableFun2 A (remainder hPA dg) := by
  apply FiniteDefinable.equiv (fun xs => remainder_iff hPA dg (xs 0) (xs 1) (xs 2))
  exact finish_defined hPA dg (.proj 0) (.proj 1) (.proj 2)

theorem remainder_stopped {gain : A → A} (dg : DefinableFun1 A gain) {height word : A}
    (stopped : height = zeroA A ∨ word = zeroA A) : remainder hPA dg height word = word :=
  (remainder_iff hPA dg height word word).mpr (finish_stopped hPA gain stopped)

theorem remainder_running {gain : A → A} (dg : DefinableFun1 A gain) {height word : A}
    (heightNe : height ≠ zeroA A) (wordNe : word ≠ zeroA A) :
    remainder hPA dg height word = remainder hPA dg (heightAfter gain height word) (unread word) := by
  apply (remainder_iff hPA dg ..).mpr
  obtain ⟨length, finalHeight, trace, stopped⟩ :=
    remainder_spec hPA dg (heightAfter gain height word) (unread word)
  refine ⟨succA A length, finalHeight, ?_, stopped⟩
  apply Iteration.prepend hPA
  rwa [next_running hPA gain heightNe wordNe]

end OpenTuring.Search.ProofCommands.ModelPlans
