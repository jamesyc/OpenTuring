module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Words
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Definability
public import OpenTuring.Calculus.CGB2.Proof.Renaming
@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2.Proof
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {E : AxiomPrefix A}
include hPA

/-- A compiled prefix preserves both successful and halting continuations. -/
def Continues (E : AxiomPrefix A) (tail word : A) (start next : Memory A) : Prop :=
  ∀ finish, TailOutcome E tail next finish → TailOutcome E word start finish

theorem continuation_defined {n : Nat} {ftail fword : (Fin n → A) → A}
    {start next : (Fin n → A) → Memory A}
    (ht : FiniteDefinableFunction L_arith A ftail) (hw : FiniteDefinableFunction L_arith A fword)
    (hs : FiniteDefinableFunction L_arith A (fun args => encodeMemory A (start args)))
    (hn : FiniteDefinableFunction L_arith A (fun args => encodeMemory A (next args))) :
    FiniteDefinable L_arith A (fun args => Continues E (ftail args) (fword args) (start args) (next args)) := by
  have stopped := (tailExecNone_defined hPA E ht hn).imp (tailExecNone_defined hPA E hw hs)
  have successBody :=
    ((tailExecSome_defined hPA E (ht.reindex Fin.castSucc) (hn.reindex Fin.castSucc) (.proj (Fin.last n))).or
      (tailExecNone_defined hPA E (ht.reindex Fin.castSucc) (hn.reindex Fin.castSucc))).imp
    ((tailExecSome_defined hPA E (hw.reindex Fin.castSucc) (hs.reindex Fin.castSucc) (.proj (Fin.last n))).or
      (tailExecNone_defined hPA E (hw.reindex Fin.castSucc) (hs.reindex Fin.castSucc)))
  have succeeds : FiniteDefinable L_arith A (fun args => ∀ code,
      TailRunsTo E (ftail args) (next args) (decodeMemory A code) →
      TailRunsTo E (fword args) (start args) (decodeMemory A code)) := by
    apply FiniteDefinable.all
    simpa only [TailRunsTo, Fin.init_def, Function.comp_def, pa_decodeMemory_encode hPA] using successBody
  refine FiniteDefinable.equiv (fun args => ?_) (stopped.and succeeds)
  simp only [pa_decodeMemory_encode hPA]
  change (∀ finish, TailOutcome E (ftail args) (next args) finish →
      TailOutcome E (fword args) (start args) finish) ↔
    (TailExecNone E (ftail args) (next args) → TailExecNone E (fword args) (start args)) ∧
    ∀ code, TailRunsTo E (ftail args) (next args) (decodeMemory A code) →
      TailRunsTo E (fword args) (start args) (decodeMemory A code)
  constructor
  · intro run
    exact ⟨run none, fun code => run (some (decodeMemory A code))⟩
  · rintro ⟨stopped, success⟩ finish
    cases finish with
    | none => exact stopped
    | some final => simpa only [TailOutcome, pa_decodeMemory_encode hPA] using success (encodeMemory A final)

/-- Pop an internally finite stack segment. -/
def Drops (E : AxiomPrefix A) (k : A) : Prop :=
  ∀ tail, ∃ word, ∀ W' W t h, IsStackExt A k W' W →
    ∃ h', Continues E tail word ⟨t, W', zeroA A, h⟩ ⟨t, W, zeroA A, h'⟩

/-- Compilation is uniform in the continuation and the pre-existing stack.
Only the number of newly retained stack cells is fixed by the proof. -/
def Compiles (E : AxiomPrefix A) (formula : A) : Prop :=
  ∃ k, ∀ tail, ∃ word, ∀ W, ∃ out h,
    IsStackExt A k out W ∧
    Continues E tail word ⟨zeroA A, W, zeroA A, zeroA A⟩ ⟨formula, out, zeroA A, h⟩

theorem memory_defined {n : Nat} {ft fw fd fh : (Fin n → A) → A}
    (ht : FiniteDefinableFunction L_arith A ft) (hw : FiniteDefinableFunction L_arith A fw)
    (hd : FiniteDefinableFunction L_arith A fd) (hh : FiniteDefinableFunction L_arith A fh) :
    FiniteDefinableFunction L_arith A
      (fun args => encodeMemory A ⟨ft args, fw args, fd args, fh args⟩) :=
  (pa_definableFun2_cPair hPA).app₂ ht
    ((pa_definableFun2_cPair hPA).app₂ hw ((pa_definableFun2_cPair hPA).app₂ hd hh))

macro "compiler_definition" h:term : tactic => `(tactic|
  repeat' first
  | assumption
  | exact FiniteDefinableFunction.proj _
  | exact FiniteDefinableFunction.const _
  | apply continuation_defined $h
  | apply pa_definable_isStackExt $h
  | apply FiniteDefinable.all
  | apply FiniteDefinable.ex
  | apply FiniteDefinable.and
  | apply FiniteDefinable.imp
  | apply memory_defined $h
  | apply (pa_definableFun2_cPair $h).app₂
  | apply (pa_definableFun1_cFst $h).comp
  | apply (pa_definableFun1_cSnd $h).comp)

theorem drops_defined : FiniteDefinable L_arith A (fun args : Fin 1 → A => Drops E (args 0)) := by
  unfold Drops
  compiler_definition hPA

theorem compiles_defined : FiniteDefinable L_arith A (fun args : Fin 1 → A => Compiles E (args 0)) := by
  unfold Compiles
  compiler_definition hPA

theorem drops (k : A) : Drops E k := by
  apply pa_induction hPA (P := Drops E) (drops_defined hPA)
  · intro tail
    refine ⟨tail, fun W' W t h ext => ?_⟩
    obtain ⟨c, d, first, _, last⟩ := ext
    have same : W' = W := first.symm.trans last
    subst same
    exact ⟨h, fun _ continuation => continuation⟩
  · intro k ih tail
    obtain ⟨word, run⟩ := ih (popWord E tail)
    refine ⟨word, fun W' W t h ext => ?_⟩
    obtain ⟨c, d, first, steps, last⟩ := ext
    let middle := betaA A c d k
    have below : ltA A k (succA A k) := ⟨zeroA A, by rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]⟩
    have initial : IsStackExt A k W' middle :=
      ⟨c, d, first, fun i hi => steps i (pa_lt_trans hPA hi below), rfl⟩
    have endStack : W = sndC A middle := by rw [← last, steps k below]
    obtain ⟨middleH, prefixRun⟩ := run W' middle t h initial
    refine ⟨fstC A middle, fun finish continuation => prefixRun finish ?_⟩
    have popped := popWord_runs hPA (d := zeroA A) (h := middleH) continuation
    rw [endStack, pa_pairC_unpairC hPA] at popped
    exact popped

theorem retrieve (k tail : A) : ∃ word, ∀ W' x W t h,
    IsStackExt A k W' (pairC A x W) →
    Continues E tail word ⟨t, W', zeroA A, h⟩ ⟨t, W, zeroA A, x⟩ := by
  obtain ⟨word, run⟩ := drops (E := E) hPA k (popWord E tail)
  refine ⟨word, fun W' x W t h ext => ?_⟩
  obtain ⟨h', next⟩ := run W' (pairC A x W) t h ext
  exact fun finish continuation => next finish (popWord_runs hPA continuation)

theorem compiles_zero : Compiles E (zeroA A) :=
  ⟨zeroA A, fun tail => ⟨tail, fun W => ⟨W, zeroA A, pa_isStackExt_zero hPA W, fun _ run => run⟩⟩⟩

theorem compiles_selected (a d h u : A) (below : leA A u d) (n : ℕ)
    (formula register : A) (leftovers : List A)
    (select : ∀ W, (shiftMemoryRep (arithmeticOperations A)) n (emitted E a d h u W) =
      ⟨formula, leftovers.foldr (pairC A) W, zeroA A, register⟩) : Compiles E formula := by
  refine ⟨ofNatA A leftovers.length, fun tail => ?_⟩
  obtain ⟨word, run⟩ := emit_runs (E := E) hPA a d h u below ((shiftWord (arithmeticOperations A)) n tail)
  refine ⟨word, fun W => ⟨leftovers.foldr (pairC A) W, register, stack_extension hPA leftovers W, ?_⟩⟩
  intro finish continuation
  apply run W finish
  apply shifts_runs hPA n
  simpa only [select W] using continuation

/-- Select any member of a finite stack prefix, retaining the zero sentinel
until it has supplied the final hypothesis register. -/
theorem select_entry {formula : A} (xs : List A) (member : formula ∈ xs) :
    ∃ (n : Nat) (register : A) (leftovers : List A), ∀ W t h,
      (shiftMemoryRep (arithmeticOperations A)) n ⟨t, (xs ++ [zeroA A]).foldr (pairC A) W, zeroA A, h⟩ =
        ⟨formula, leftovers.foldr (pairC A) W, zeroA A, register⟩ := by
  induction xs with
  | nil => simp at member
  | cons p ps ih =>
    rcases List.mem_cons.mp member with rfl | later
    · cases ps with
      | nil =>
        refine ⟨2, zeroA A, [], fun W t h => ?_⟩
        simp [shiftMemoryRep, shiftMemory, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
      | cons q qs =>
        refine ⟨2, q, qs ++ [zeroA A], fun W t h => ?_⟩
        simp [shiftMemoryRep, shiftMemory, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
    · obtain ⟨n, register, leftovers, select⟩ := ih later
      refine ⟨n + 1, register, leftovers, fun W t h => ?_⟩
      simpa only [shiftMemoryRep, shiftMemory, List.cons_append, List.foldr_cons,
        pa_fstC_pairC hPA, pa_sndC_pairC hPA] using select W h p

noncomputable def axiomEntries (E : AxiomPrefix A) (a d h u : A) : List A :=
  [cAxA16SwA A a d h, cAxA5'SwA A a d h, cAxA2SwA A d h,
    cAxA7SwA A a d h u, cQSwA A u (zeroA A)] ++ E.entries

theorem compiles_entry (a d h u : A) (below : leA A u d) {formula : A}
    (member : formula ∈ axiomEntries E a d h u) : Compiles E formula := by
  obtain ⟨n, register, leftovers, select⟩ := select_entry hPA _ member
  apply compiles_selected hPA a d h u below n formula register leftovers
  intro W
  simpa only [emitted, axiomEntries, List.append_assoc] using select W _ _

theorem compiles_a16 (a d h : A) : Compiles E (cAxA16SwA A a d h) :=
  compiles_entry hPA a d h (zeroA A) (pa_zero_le hPA d) (by simp [axiomEntries])

theorem compiles_a5 (a d h : A) : Compiles E (cAxA5'SwA A a d h) :=
  compiles_entry hPA a d h (zeroA A) (pa_zero_le hPA d) (by simp [axiomEntries])

theorem compiles_a2 (d h : A) : Compiles E (cAxA2SwA A d h) :=
  compiles_entry hPA (zeroA A) d h (zeroA A) (pa_zero_le hPA d) (by simp [axiomEntries])

theorem compiles_a7 (a d h u : A) (below : leA A u d) : Compiles E (cAxA7SwA A a d h u) :=
  compiles_entry hPA a d h u below (by simp [axiomEntries])

theorem compiles_gate (a d h : A) (ad : a ≠ d) (ah : a ≠ h) : Compiles E (cAxGSwA A a d h) := by
  apply compiles_selected hPA a d h (zeroA A) (pa_zero_le hPA d) 0 _ (zeroA A)
    (axiomEntries E a d h (zeroA A) ++ [zeroA A])
  intro W
  dsimp only [shiftMemoryRep, emitted, axiomEntries]
  rw [ite_eq_left (show a ≠ d ∧ a ≠ h from ⟨ad, ah⟩)]

theorem compiles_axiom {formula : A} (member : formula ∈ E.entries) : Compiles E formula :=
  compiles_entry hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A)
    (pa_le_refl hPA _) (List.mem_append_right _ member)

theorem compiles_mp (reset : Reset E) {a b : A}
    (implication : Compiles E (cISwA A a b)) (antecedent : Compiles E a) : Compiles E b := by
  obtain ⟨k1, compile1⟩ := implication
  obtain ⟨k2, compile2⟩ := antecedent
  refine ⟨k1, fun tail => ?_⟩
  let endWord := (consCommand (arithmeticOperations A)) (.mp b) (reset.push ((shiftWord (arithmeticOperations A)) 2 tail))
  obtain ⟨getWord, getRun⟩ := retrieve (E := E) hPA k2 endWord
  obtain ⟨word2, run2⟩ := compile2 getWord
  obtain ⟨word1, run1⟩ := compile1 (reset.push word2)
  refine ⟨word1, fun W => ?_⟩
  obtain ⟨W1, h1, ext1, next1⟩ := run1 W
  obtain ⟨W2, h2, ext2, next2⟩ := run2 (pairC A (cISwA A a b) W1)
  refine ⟨W1, zeroA A, ext1, fun finish continuation => next1 finish ?_⟩
  apply reset.runs
  apply next2 finish
  apply getRun W2 (cISwA A a b) W1 a h2 ext2 finish
  have cleared := resetWord_runs hPA reset (d := b) continuation
  simpa only [endWord, pa_zero_add hPA] using
    outcome_mp_eq hPA (t := a) (d := zeroA A) (x := b) (w := W1)
      (by simpa only [pa_zero_add hPA] using cleared)

theorem compiles_gen (reset : Reset E)
    (d : A) {p : A} (proof : Compiles E p) : Compiles E (cQSwA A d p) := by
  classical
  let axVar := if d = zeroA A then ofNatA A 1 else zeroA A
  have distinct : axVar ≠ d := by
    dsimp only [axVar]
    split_ifs with same
    · rw [same]
      exact (basicLaws_of_model hPA).succ_ne_zero (zeroA A)
    · exact Ne.symm same
  obtain ⟨k, compile⟩ := proof
  refine ⟨k, fun tail => ?_⟩
  obtain ⟨clean, cleanRun⟩ := drops (E := E) hPA (ofNatA A E.entries.length) tail
  let afterAX := (shiftWord (arithmeticOperations A)) 6 clean
  let afterPush := (consCommand (arithmeticOperations A)) (.mp d)
    ((consCommand (arithmeticOperations A)) .shift ((consCommand (arithmeticOperations A)) (.ax axVar (zeroA A) (zeroA A)) afterAX))
  obtain ⟨word, run⟩ := compile (reset.push afterPush)
  refine ⟨word, fun W => ?_⟩
  obtain ⟨out, h, ext, next⟩ := run W
  let extra := (E.entries ++ [zeroA A]).foldr (pairC A) out
  obtain ⟨h', cleanNext⟩ := cleanRun (sndC A extra) out (cQSwA A d p) (fstC A extra)
    (stack_tail_extension hPA E.entries out)
  refine ⟨out, h', ext, fun finish continuation => next finish ?_⟩
  apply reset.runs
  apply outcome_mp_ne hPA (t := zeroA A) (d := zeroA A) (h := zeroA A) (x := d)
    (zero_ne_imp hPA _ _)
  rw [pa_zero_add hPA]
  apply outcome_shift hPA
  apply tail_ax hPA (by simpa only [(basicLaws_of_model hPA).add_zero] using distinct)
  simp only [(basicLaws_of_model hPA).add_zero, List.foldr_append, List.foldr_cons, List.foldr_nil]
  dsimp only [afterAX, shiftWord]
  iterate 5 apply outcome_shift hPA
  have last := outcome_shift hPA (t := cAxA7SwA A axVar d p d)
    (cleanNext finish continuation)
  simpa only [extra, List.foldr_append, List.foldr_cons, List.foldr_nil,
    pa_pairC_unpairC hPA] using last

theorem compiles_proof (reset : Reset E)
    {p : A} (proof : CProofA A p) : Compiles E (swA A hPA p) :=
  cProof_eliminate_sw hPA (compiles_defined hPA) {
    zero := compiles_zero hPA
    a16 := compiles_a16 hPA
    a5 := compiles_a5 hPA
    a2 := compiles_a2 hPA
    a7 := compiles_a7 hPA
    gate := compiles_gate hPA
    mp := compiles_mp hPA reset
    gen := compiles_gen hPA reset } proof

theorem compiles_discharge (reset : Reset E)
    (premises : List A) {conclusion : A}
    (axioms : ∀ p ∈ premises, Compiles E p)
    (proof : Compiles E (premises.foldr (cISwA A) conclusion)) : Compiles E conclusion := by
  induction premises with
  | nil => exact proof
  | cons p ps ih =>
    exact ih (fun q hq => axioms q (List.mem_cons_of_mem p hq))
      (compiles_mp hPA reset proof (axioms p (List.mem_cons_self)))

/-- A compiled contradiction yields one model-valued word which halts from
every initial memory. This is the interface needed by fair enumeration. -/
theorem halting_word (reset : Reset E)
    (proof : Compiles E (ofNatA A 1)) : ∃ word, ∀ m, TailExecNone E word m := by
  obtain ⟨k, compile⟩ := proof
  let haltTail := reset.push ((shiftWord (arithmeticOperations A)) 2 (zeroA A))
  have haltAfter (out h : A) : TailOutcome E haltTail ⟨ofNatA A 1, out, zeroA A, h⟩ none := by
    apply reset.runs
    apply outcome_shift hPA
    apply tail_none_stop hPA
    simp [stepWord, pa_decodeStep_wrapCommand hPA, stepCommand, pa_zero_add hPA]
  obtain ⟨word, run⟩ := compile haltTail
  refine ⟨reset.push word, fun m => ?_⟩
  obtain ⟨out, h, _, next⟩ := run (pairC A m.t m.w)
  exact reset.runs (finish := none) (next none (haltAfter out h))

theorem proof_halting_word (reset : Reset E)
    (proof : CProofA A (ofNatA A 1)) : ∃ word, ∀ m, TailExecNone E word m :=
  halting_word hPA reset (by simpa only [pa_swA_one hPA] using compiles_proof hPA reset proof)

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
