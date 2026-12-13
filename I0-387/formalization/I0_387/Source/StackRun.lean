module
public import I0_387.Source.LetterRun
public import I0_387.Source.NumberWord
public import I0_387.Source.WordBinding


@[expose] public section

/-! Register semantics for complete operator calls. The stack is a Cantor-coded
suffix under the accumulator. Its bottom pair and all unrelated registers are free. -/
namespace I0_387.Source.CounterMacros
open OpenTuring.RegisterMachine.Observable OpenTuring.Encoding.Pairing.Cantor

/-- The two scratch positions are zero at letter boundaries. -/
def bank (base : (Store Nat)) (top tail a b c : Nat) : (Store Nat)
  | 1 => top | 2 => tail | 3 => c | 4 => a | 5 => b | 6 | 7 => 0 | i => base i

def pack (bottom : Nat × Nat) : List Nat → Nat × Nat
  | [] => bottom
  | x :: more => let (t,k) := pack bottom more; (x, pair t k)

def store (base : (Store Nat)) (bottom : Nat × Nat) (s : Stack Nat) : (Store Nat) :=
  bank base (pack bottom s.values).1 (pack bottom s.values).2 s.a s.b s.c

local macro "by_register" : tactic =>
  `(tactic| (funext i; rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [bank, Atom.effect, consume, bump, OpenTuring.Store.set, embed, pairSlots, splitSlots,
      List.foldl, OpenTuring.Encoding.Pairing.Cantor.unpair_pair, show OpenTuring.Encoding.Pairing.Cantor.pair 0 0 = 0 from rfl,
      List.count_cons, Nat.mul_comm 4] <;> try omega))

private theorem push_bank (base t k a b c) :
    pushAtoms.foldl Atom.effect (bank base t k a b c) = bank base 0 (pair t k) a b c := by
  unfold pushAtoms
  by_register

private theorem combine_bank (base t l k a b c) :
    combineAtoms.foldl Atom.effect (bank base t (pair l k) a b c) =
      bank base (4*pair t l) k a b c := by
  unfold combineAtoms
  by_register

private theorem scale (n : Nat) (base t k a b c) :
    (List.replicate n (.add 1)).foldl Atom.effect (bank base t k a b c) =
      bank base (t+n) k a b c := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have once : Atom.effect (bank base t k a b c) (.add 1) = bank base (t+1) k a b c := by
      by_register
    rw [List.replicate_succ, List.foldl_cons, once, ih]; congr 1; omega

theorem numeric_bank (base t k a b c n) :
    (Glyph.number n).atoms.foldl Atom.effect (bank base t k a b c) =
      bank base n (pair t k) a b c := by
  simp [Glyph.atoms, List.foldl_append, push_bank, scale]

theorem binary_bank (base t l k a b c tag) :
    (Glyph.binary tag).atoms.foldl Atom.effect (bank base t (pair l k) a b c) =
      bank base (taggedNat tag l t) k a b c := by
  simp only [Glyph.atoms, List.foldl_append, combine_bank, scale]
  simp [taggedNat,
    OpenTuring.Encoding.Pairing.Cantor.pair]

/-- The original dynamic label variables use slots 4, 5 and 3 for a, b and c. -/
theorem parameter_bank (base t k a b c) :
    (Glyph.param 4).atoms.foldl Atom.effect (bank base t k a b c) = bank base a (pair t k) a b c ∧
    (Glyph.param 5).atoms.foldl Atom.effect (bank base t k a b c) = bank base b (pair t k) a b c ∧
    (Glyph.param 3).atoms.foldl Atom.effect (bank base t k a b c) = bank base c (pair t k) a b c := by
  simp only [Glyph.atoms, List.foldl_append, push_bank]
  constructor <;> (try constructor) <;> by_register

theorem labels_bank (base t k a b c) :
    (Glyph.add 4).atoms.foldl Atom.effect (bank base t k a b c) = bank base t k (a+1) b c ∧
    (Glyph.add 5).atoms.foldl Atom.effect (bank base t k a b c) = bank base t k a (b+1) c ∧
    (Glyph.add 3).atoms.foldl Atom.effect (bank base t k a b c) = bank base t k a b (c+1) ∧
    (Glyph.clear 4).atoms.foldl Atom.effect (bank base t k a b c) = bank base t k 0 b c ∧
    (Glyph.clear 5).atoms.foldl Atom.effect (bank base t k a b c) = bank base t k a 0 c ∧
    (Glyph.clear 3).atoms.foldl Atom.effect (bank base t k a b c) = bank base t k a b 0 := by
  simp only [Glyph.atoms]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> by_register


/-- The sequence of complete local runs, including every micro-instruction. -/
inductive Calls : List Char → (Store Nat) → (Store Nat) → Prop
  | nil (s) : Calls [] s s
  | cons {c word pc s t u} (atEntry : start c = some pc)
      (localRun : Runs (code c) pc s MacroProgram.exit t)
      (more : Calls word t u) : Calls (c::word) s u

private theorem num_effect {ch g} (supported : ch ∈ alphabet.toList)
    (desc : glyph ch = some g) {s u : Stack Nat} (moves : numStep nativeOps s ch = some u)
    (base bottom) : g.atoms.foldl Atom.effect (store base bottom s) = store base bottom u := by
  obtain ⟨a,b,c,vs⟩ := s
  have lp := labels_bank base (pack bottom vs).1 (pack bottom vs).2 a b c
  have pp := parameter_bank base (pack bottom vs).1 (pack bottom vs).2 a b c
  obtain ⟨la,lb,lc,lx,ly,lz⟩ := lp
  obtain ⟨pa,pb,pcc⟩ := pp
  simp [alphabet] at supported
  rcases supported with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst ch
  all_goals simp [glyph] at desc
  all_goals subst g
  all_goals first
    | (simp [numStep] at moves; subst u;
       simpa [store, pack, nativeOps] using la)
    | (simp [numStep] at moves; subst u;
       solve | simpa [store,pack,nativeOps] using lb | simpa [store,pack,nativeOps] using lc
             | simpa [store,pack,nativeOps] using lx | simpa [store,pack,nativeOps] using ly
             | simpa [store,pack,nativeOps] using lz | simpa [store,pack,nativeOps] using pa
             | simpa [store,pack,nativeOps] using pb | simpa [store,pack,nativeOps] using pcc)
    | (simp [numStep] at moves; subst u; simp [store,pack,numeric_bank,nativeOps])
    | (rcases vs with _|⟨r,_|⟨l,rest⟩⟩ <;> simp [numStep] at moves; subst u;
       simp [store,pack,binary_bank,nativeOps])

private theorem head_contract {ch} (checked : checks ch) :
    ∃ pc g, start ch = some pc ∧ glyph ch = some g := by
  cases hs : start ch <;> cases hg : glyph ch <;> simp_all [checks]

theorem calls_of_fold {word : List Char} {s u : Stack Nat}
    (allowed : ∀ c ∈ word, c ∈ alphabet.toList ∧ checks c)
    (run : word.foldlM (numStep nativeOps) s = some u) (base bottom) :
    Calls word (store base bottom s) (store base bottom u) := by
  induction word generalizing s with
  | nil =>
    have h : s = u := Option.some.inj run
    subst u; exact .nil _
  | cons c word ih =>
    obtain ⟨legal,checked⟩ := allowed c (by simp)
    obtain ⟨pc,g,hpc,hg⟩ := head_contract checked
    cases h : numStep nativeOps s c with
    | none => simp [List.foldlM_cons,h] at run
    | some t =>
      simp [List.foldlM_cons,h] at run
      have move := letter_run checked hpc hg (store base bottom s)
      rw [num_effect legal hg h base bottom] at move
      exact .cons hpc move (ih (fun x hx => allowed x (by simp [hx])) run)


theorem membership_properties {c} (h : c ∈ alphabet.toList) : checks c ∧ c.toNat < 128 := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  have bound : i < 23 := hi
  have letter : alphabet[i]! = c := by simpa [getElem!_pos,show i < alphabet.size from hi] using e
  have ascii : ∀ j : Fin 23, alphabet[j.val]!.toNat < 128 := by decide +kernel
  exact letter ▸ ⟨letter_checks ⟨i,bound⟩,ascii ⟨i,bound⟩⟩

set_option maxRecDepth 16000 in
theorem permitted387 : ∀ c ∈ word387, c ∈ alphabet.toList := by
  have closed : word387.all (fun c => alphabet.contains c) = true := by decide +kernel
  simpa using List.all_eq_true.mp closed

theorem calls387 (base bottom tail) :
    Calls word387 (store base bottom ⟨0,0,0,tail⟩)
      (store base bottom ⟨0,0,0,revised.rank.code nativeOps :: choice.code nativeOps :: tail⟩) :=
  calls_of_fold (fun c h => ⟨permitted387 c h,(membership_properties (permitted387 c h)).1⟩)
    (native_output387 tail) base bottom

end I0_387.Source.CounterMacros
