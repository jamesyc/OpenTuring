module
public import I0_387.Arithmetic.Letters
public import I0_387.Arithmetic.SymbolicCodes
public import I0_387.Source.StackRun


@[expose] public section

/-! Register effects of stack letters in an arbitrary arithmetic model.
The input stack and its bottom pair are model-valued; the fixed EXTRA
word's three label counters remain small syntax-level natural numbers. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native.Program
open I0_387.Source
open I0_387.Source.CounterMacros (Glyph Atom pushAtoms combineAtoms glyph alphabet checks start)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open OpenTuring.Search.CounterExpressions (modelTag)
open SymbolicCodes (modelOps)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The two scratch positions are zero at letter boundaries. -/
def bank (base : Store V) (top tail a b c : V) : Store V
  | 1 => top | 2 => tail | 3 => c | 4 => a | 5 => b | 6 | 7 => 0 | i => base i

noncomputable def pack (bottom : V × V) : List V → V × V
  | [] => bottom
  | x :: more => let (t,k) := pack bottom more; (x, cantor t k)

noncomputable def store (base : Store V) (bottom : V × V) (s : Stack V) : Store V :=
  bank base (pack bottom s.values).1 (pack bottom s.values).2 (s.a : V) (s.b : V) (s.c : V)

local macro "by_register" : tactic =>
  `(tactic| (funext i; rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [bank, effect, consume,  OpenTuring.Store.set, paired,unpaired,
      List.foldl, cantorLeft_pair,cantorRight_pair,cantor_zero,
      List.count_cons,mul_comm]))

private theorem push_bank (base : Store V) (t k a b c : V) :
    pushAtoms.foldl effect (bank base t k a b c) = bank base 0 (cantor t k) a b c := by
  unfold pushAtoms
  by_register

private theorem combine_bank (base : Store V) (t l k a b c : V) :
    combineAtoms.foldl effect (bank base t (cantor l k) a b c) =
      bank base (4*cantor t l) k a b c := by
  unfold combineAtoms
  by_register

private theorem scale (n : Nat) (base : Store V) (t k a b c : V) :
    (List.replicate n (.add 1)).foldl effect (bank base t k a b c) =
      bank base (t+(n : V)) k a b c := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have once : effect (bank base t k a b c) (.add 1) = bank base (t+1) k a b c := by
      by_register
    rw [List.replicate_succ, List.foldl_cons, once, ih]; congr 1; simp [Nat.cast_succ,add_assoc,add_comm (1 : V)]

theorem numeric_bank (base : Store V) (t k a b c : V) (n : Nat) :
    (Glyph.number n).atoms.foldl effect (bank base t k a b c) =
      bank base (n : V) (cantor t k) a b c := by
  simp [Glyph.atoms, List.foldl_append, push_bank, scale]

theorem binary_bank (base : Store V) (t l k a b c : V) (tag : Nat) :
    (Glyph.binary tag).atoms.foldl effect (bank base t (cantor l k) a b c) =
      bank base (modelTag 4 tag l t) k a b c := by
  simp only [Glyph.atoms, List.foldl_append, combine_bank, scale]
  rfl

/-- The original dynamic label variables use slots 4, 5 and 3 for a, b and c. -/
theorem parameter_bank (base : Store V) (t k a b c : V) :
    (Glyph.param 4).atoms.foldl effect (bank base t k a b c) = bank base a (cantor t k) a b c ∧
    (Glyph.param 5).atoms.foldl effect (bank base t k a b c) = bank base b (cantor t k) a b c ∧
    (Glyph.param 3).atoms.foldl effect (bank base t k a b c) = bank base c (cantor t k) a b c := by
  simp only [Glyph.atoms, List.foldl_append, push_bank]
  constructor <;> (try constructor) <;> by_register

theorem labels_bank (base : Store V) (t k a b c : V) :
    (Glyph.add 4).atoms.foldl effect (bank base t k a b c) = bank base t k (a+1) b c ∧
    (Glyph.add 5).atoms.foldl effect (bank base t k a b c) = bank base t k a (b+1) c ∧
    (Glyph.add 3).atoms.foldl effect (bank base t k a b c) = bank base t k a b (c+1) ∧
    (Glyph.clear 4).atoms.foldl effect (bank base t k a b c) = bank base t k 0 b c ∧
    (Glyph.clear 5).atoms.foldl effect (bank base t k a b c) = bank base t k a 0 c ∧
    (Glyph.clear 3).atoms.foldl effect (bank base t k a b c) = bank base t k a b 0 := by
  simp only [Glyph.atoms]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> by_register


structure Values (V : Type) where
  a : V
  b : V
  c : V
  values : List V

noncomputable def snapshot (base : Store V) (bottom : V × V) (s : Values V) : Store V :=
  bank base (pack bottom s.values).1 (pack bottom s.values).2 s.a s.b s.c

noncomputable def wordStep (s : Values V) (op : Char) : Option (Values V) := do
  match op with
  | 'A' => return {s with a := s.a+1} | 'B' => return {s with b := s.b+1}
  | 'C' => return {s with c := s.c+1} | 'X' => return {s with a := 0}
  | 'Y' => return {s with b := 0} | 'Z' => return {s with c := 0}
  | 'a' => return {s with values := s.a :: s.values}
  | 'b' => return {s with values := s.b :: s.values}
  | 'c' => return {s with values := s.c :: s.values}
  | ch =>
    if ch.isDigit then return {s with values := (ch.toNat-'0'.toNat : Nat) :: s.values}
    let r :: l :: rest := s.values | none
    let tag ← match ch with
      | 'i' => some 0 | 'm' => some 1 | 'u' => some 2 | 'e' => some 3 | _ => none
    return {s with values := modelTag 4 tag l r :: rest}

/-- The four binary glyphs have the same stack effect, parametrized by their tag. -/
private noncomputable def binaryResult (tag : Nat) (s : Values V) : Option (Values V) :=
  match s.values with
  | r :: l :: rest => some {s with values := modelTag 4 tag l r :: rest}
  | _ => none

private theorem binary_effect {tag : Nat} {s u : Values V}
    (moves : binaryResult tag s = some u) (base : Store V) (bottom : V × V) :
    (Glyph.binary tag).atoms.foldl effect (snapshot base bottom s) = snapshot base bottom u := by
  obtain ⟨a, b, c, vs⟩ := s
  rcases vs with _ | ⟨r, _ | ⟨l, rest⟩⟩
  · cases moves
  · cases moves
  · cases moves
    exact binary_bank base r l (cantor (pack bottom rest).1 (pack bottom rest).2) a b c tag

theorem word_effect {ch g} (supported : ch ∈ alphabet.toList) (desc : glyph ch = some g)
    {s u : Values V} (moves : wordStep s ch = some u) (base : Store V) (bottom : V × V) :
    g.atoms.foldl effect (snapshot base bottom s) = snapshot base bottom u := by
  obtain ⟨a,b,c,vs⟩ := s
  have lp := labels_bank base (pack bottom vs).1 (pack bottom vs).2 a b c
  have pp := parameter_bank base (pack bottom vs).1 (pack bottom vs).2 a b c
  obtain ⟨la,lb,lc,lx,ly,lz⟩ := lp
  obtain ⟨pa,pb,pcc⟩ := pp
  simp [alphabet] at supported
  rcases supported with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst ch
  all_goals as_aux_lemma =>
    simp [glyph] at desc
    subst g
    first
      | exact binary_effect moves base bottom
      | (simp [wordStep] at moves; subst u;
         solve | simpa [snapshot,pack] using la | simpa [snapshot,pack] using lb
               | simpa [snapshot,pack] using lc | simpa [snapshot,pack] using lx
               | simpa [snapshot,pack] using ly | simpa [snapshot,pack] using lz
               | simpa [snapshot,pack] using pa | simpa [snapshot,pack] using pb
               | simpa [snapshot,pack] using pcc)
      | (simp [wordStep] at moves; subst u; simp [snapshot,pack,numeric_bank])


noncomputable def liftValues (s : Stack V) : Values V := ⟨s.a,s.b,s.c,s.values⟩

theorem wordStep_lift {ch} (supported : ch ∈ alphabet.toList) (s : Stack V) :
    wordStep (liftValues s) ch = (numStep modelOps s ch).map liftValues := by
  obtain ⟨a,b,c,vs⟩ := s
  simp [alphabet] at supported
  rcases supported with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst ch
  all_goals as_aux_lemma =>
    first
    | rfl
    | solve | simp [wordStep, numStep, liftValues, modelOps]
    | rcases vs with _ | ⟨r, _ | ⟨l, rest⟩⟩ <;> rfl

theorem word_fold_lift {word : List Char} {s t : Stack V}
    (allowed : ∀ c ∈ word, c ∈ alphabet.toList)
    (run : word.foldlM (numStep modelOps) s = some t) :
    word.foldlM wordStep (liftValues s) = some (liftValues t) := by
  induction word generalizing s with
  | nil => exact congrArg (Option.map liftValues) run
  | cons c more ih =>
    cases step : numStep modelOps s c with
    | none => simp [List.foldlM_cons,step] at run
    | some u =>
      simp [List.foldlM_cons,step] at run
      rw [List.foldlM_cons,wordStep_lift (allowed c (by simp)),step]
      exact ih (fun d hd => allowed d (by simp [hd])) run

attribute [local irreducible] List.foldlM Named.code modelOps word387 wordStep

set_option maxRecDepth 10000 in
theorem extra_fold (tail : List V) :
    word387.foldlM wordStep (⟨0,0,0,tail⟩ : Values V) =
      some ⟨0,0,0,revised.rank.code modelOps :: choice.code modelOps :: tail⟩ := by
  have permitted := I0_387.Source.CounterMacros.permitted387
  have one : (modelOps (V := V)).mem ((modelOps (V := V)).lit 0) ((modelOps (V := V)).lit 0) =
      (modelOps (V := V)).lit 1 := by simp [modelOps,modelTag,cantor_zero]
  have run := numRun387 (modelOps (V := V)) one tail
  have lifted := word_fold_lift (word := word387) (s := ⟨0,0,0,tail⟩)
    (t := ⟨0,0,0,revised.rank.code modelOps :: choice.code modelOps :: tail⟩) permitted run
  simpa only [liftValues,Nat.cast_zero] using lifted

end I0_387Native.Program
