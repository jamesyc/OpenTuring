module
public import Std

@[expose] public section

/-! Model-coded Hilbert proof books. Index zero is the oldest line. Adding a
line at the tail preserves all old indices. The stated goal can occur anywhere.
The line constructors describe the native proof rules. -/
namespace OpenTuring.Calculus.SevenHead.Books

variable {N : Type}

/-- Interface of the arithmetic model's coded finite sequences and index order.
Concatenation shifts the indices of the right book. -/
structure Sequences (N : Type) where
  zero : N
  succ : N → N
  lt : N → N → Prop
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  noZero : ∀ i, ¬lt i zero
  cut : ∀ i j, lt i (succ j) ↔ lt i j ∨ i = j
  seq : N → Prop
  len : N → N
  get : N → N → N
  empty : N
  empty_ok : seq empty
  empty_len : len empty = zero
  snoc : N → N → N
  snoc_ok : ∀ {b} f, seq b → seq (snoc b f)
  snoc_len : ∀ {b} f, seq b → len (snoc b f) = succ (len b)
  snoc_old : ∀ {b i} f, seq b → lt i (len b) → get (snoc b f) i = get b i
  snoc_last : ∀ {b} f, seq b → get (snoc b f) (len b) = f
  add : N → N → N
  add_mono : ∀ a {i j}, lt i j → lt (add a i) (add a j)
  left_lt : ∀ {i a} b, lt i a → lt i (add a b)
  split : ∀ {i a b}, lt i (add a b) → lt i a ∨ ∃ j, lt j b ∧ i = add a j
  concat : ∀ {a b}, seq a → seq b → ∃ joined, seq joined ∧ len joined = add (len a) (len b) ∧
    (∀ i, lt i (len a) → get joined i = get a i) ∧
    (∀ j, lt j (len b) → get joined (add (len a) j) = get b j)

structure Operators (N : Type) where
  imp : N → N → N
  all : N → N → N

structure Presentation (N : Type) where
  firstAxiom : N
  secondAxiom : N
  heads : N → N → N → N → List N
  bundle : N → N → N → N

variable (B : Sequences N) (K : Operators N) (T : Presentation N)

inductive Line (book i : N) : N → Prop where
  | truth : Line book i B.zero
  | firstAxiom : Line book i T.firstAxiom
  | secondAxiom : Line book i T.secondAxiom
  | head (a b c x f) : f ∈ T.heads a b c x → Line book i f
  | bundle (a b c) : c ≠ a → c ≠ b → Line book i (T.bundle a b c)
  | gen (label j) : B.lt j i → Line book i (K.all label (B.get book j))
  | mp (a f j k) : B.lt j i → B.lt k i → B.get book j = a → B.get book k = K.imp a f → Line book i f

def Valid (book : N) := B.seq book ∧ ∀ i, B.lt i (B.len book) → Line B K T book i (B.get book i)
def Has (book f : N) := ∃ i, B.lt i (B.len book) ∧ B.get book i = f
def Proves (f : N) := ∃ book, Valid B K T book ∧ Has B book f

variable {B K T}

private theorem Line.reindex {old new i j f} (line : Line B K T old i f) (idx : N → N)
    (before : ∀ k, B.lt k i → B.lt (idx k) j)
    (read : ∀ k, B.lt k i → B.get new (idx k) = B.get old k) : Line B K T new j f := by
  cases line with
  | truth => exact .truth
  | firstAxiom => exact .firstAxiom
  | secondAxiom => exact .secondAxiom
  | head a b c x v h => exact .head a b c x _ h
  | bundle a b c h₁ h₂ => exact .bundle a b c h₁ h₂
  | gen label k h => simpa only [read k h] using Line.gen (B:=B) (K:=K) (T:=T) (book:=new) label (idx k) (before _ h)
  | mp a f k l hk hl p q => exact .mp a f _ _ (before _ hk) (before _ hl) ((read _ hk).trans p) ((read _ hl).trans q)

private theorem snoc_proves {book f} (good : Valid B K T book) (line : Line B K T book (B.len book) f) :
    Proves B K T f := by
  let seq := good.1
  have old := fun i (h : B.lt i (B.len book)) => B.snoc_old f seq h
  have last := B.snoc_last f seq
  have len := B.snoc_len f seq
  refine ⟨B.snoc book f, ⟨B.snoc_ok f seq,?_⟩, B.len book, len ▸ (B.cut _ _).mpr (.inr rfl), last⟩
  intro i hi
  rw [len] at hi
  obtain earlier | rfl := (B.cut _ _).mp hi
  · rw [old i earlier]
    exact (good.2 i earlier).reindex id (fun _ h => h) (fun _ h => old _ (B.trans h earlier))
  · rw [last]
    exact line.reindex id (fun _ h => h) old

theorem Proves.single {f} (line : Line B K T B.empty (B.len B.empty) f) : Proves B K T f :=
  snoc_proves ⟨B.empty_ok, fun i h => (B.noZero i (B.empty_len ▸ h)).elim⟩ line

theorem Proves.gen {f} (h : Proves B K T f) (label : N) : Proves B K T (K.all label f) := by
  obtain ⟨book,good,i,hi,rfl⟩ := h
  exact snoc_proves good (.gen label i hi)

theorem Proves.mp {a f} (p : Proves B K T a) (q : Proves B K T (K.imp a f)) : Proves B K T f := by
  obtain ⟨left,L,i,hi,ha⟩ := p
  obtain ⟨right,R,j,hj,him⟩ := q
  obtain ⟨joined,seq,len,old,new⟩ := B.concat L.1 R.1
  have good : Valid B K T joined := by
    refine ⟨seq,?_⟩; intro k hk; rw [len] at hk
    obtain first | ⟨m,hm,rfl⟩ := B.split hk
    · rw [old k first]
      exact (L.2 k first).reindex id (fun _ h => h) (fun _ h => old _ (B.trans h first))
    · rw [new m hm]
      exact (R.2 m hm).reindex (B.add (B.len left)) (fun _ h => B.add_mono _ h)
        (fun _ h => new _ (B.trans h hm))
  apply snoc_proves good
  exact .mp a f i (B.add (B.len left) j) (len ▸ B.left_lt _ hi) (len ▸ B.add_mono _ hj)
    ((old i hi).trans ha) ((new j hj).trans him)

/-- All changes to designated axioms. The common heads can be permuted.
The bundle conversion is an actual target proof at every lawful parameter tuple. -/
structure Replacements (B : Sequences N) (K : Operators N) (old new : Presentation N) : Prop where
  firstAxiom : Proves B K new old.firstAxiom
  secondAxiom : Proves B K new old.secondAxiom
  heads : ∀ a b c x f, f ∈ old.heads a b c x → f ∈ new.heads a b c x
  bundle : ∀ a b c, c ≠ a → c ≠ b → Proves B K new (K.imp (new.bundle a b c) (old.bundle a b c))

/-- Induction over the entries of a single book. A model supplies this
only for predicates of the complexity its induction principle covers. -/
def LineInduction (B : Sequences N) (P : N → Prop) : Prop :=
  ∀ book, (∀ i, B.lt i (B.len book) →
    (∀ j, B.lt j i → P (B.get book j)) → P (B.get book i)) →
    ∀ i, B.lt i (B.len book) → P (B.get book i)

theorem interpret {P : N → Prop} (induct : LineInduction B P)
    (truth : P B.zero) (firstAxiom : P T.firstAxiom) (secondAxiom : P T.secondAxiom)
    (head : ∀ a b c x f, f ∈ T.heads a b c x → P f)
    (bundle : ∀ a b c, c ≠ a → c ≠ b → P (T.bundle a b c))
    (generalize : ∀ label f, P f → P (K.all label f))
    (detach : ∀ a f, P a → P (K.imp a f) → P f)
    {f : N} (proof : Proves B K T f) : P f := by
  obtain ⟨book,good,w,hw,rfl⟩ := proof
  apply induct book _ w hw
  intro i inside before
  have line := good.2 i inside
  generalize value : B.get book i = f at line ⊢
  cases line with
  | truth => exact truth
  | firstAxiom => exact firstAxiom
  | secondAxiom => exact secondAxiom
  | head a b c x f member => exact head a b c x _ member
  | bundle a b c ha hb => exact bundle a b c ha hb
  | gen label j earlier => exact generalize label _ (before j earlier)
  | mp a f j k hj hk p q => exact detach a _ (p ▸ before j hj) (q ▸ before k hk)

/-- Interpret source lines as target derivations, including model-length books. -/
theorem substitute {old new} (changes : Replacements B K old new)
    (induct : LineInduction B (Proves B K new)) {f} (proof : Proves B K old f) :
    Proves B K new f :=
  interpret induct (Proves.single .truth) changes.firstAxiom changes.secondAxiom
    (fun a b c x f h => Proves.single (.head a b c x f (changes.heads a b c x f h)))
    (fun a b c ha hb => Proves.mp (Proves.single (.bundle a b c ha hb)) (changes.bundle a b c ha hb))
    (fun label _ h => h.gen label) (fun _ _ => Proves.mp) proof

end OpenTuring.Calculus.SevenHead.Books
