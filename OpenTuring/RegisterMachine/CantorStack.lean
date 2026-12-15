module
public import OpenTuring.RegisterMachine.Macros
public import OpenTuring.RegisterMachine.RegisterGuard

/-! An optional eight-register Cantor stack, not a constraint on register machines.
The caller supplies a map from source addresses to labels and evidence of the
actual program instructions; the map need not be injective. O and L are scratch,
T holds the top, R/B/C the three inputs, S the saved stack and W the word. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.CantorStack
open OpenTuring.Encoding.Pairing OpenTuring.RegisterMachine.Macros

abbrev Register := Fin 8

/-- The literal physical order O,T,R,B,C,L,S,W, at any value type. -/
def bank {V : Type u} (o t r b c l s w : V) : Register → V :=
  fun k => match k.val with
  | 0 => o | 1 => t | 2 => r | 3 => b | 4 => c | 5 => l | 6 => s | _ => w

theorem register_cases (r : Register) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
  have cases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨
      r.val = 5 ∨ r.val = 6 ∨ r.val = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (.inl (Fin.ext h))))
  · exact .inr (.inr (.inr (.inr (.inl (Fin.ext h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (Fin.ext h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (Fin.ext h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (Fin.ext h)))))))

@[simp] theorem set_O {V : Type u} (o t r b c l s w x : V) :
    Store.set (bank o t r b c l s w) 0 x = bank x t r b c l s w := by
  funext k
  rcases register_cases k with h | h | h | h | h | h | h | h <;> subst k <;> rfl

@[simp] theorem set_T {V : Type u} (o t r b c l s w x : V) :
    Store.set (bank o t r b c l s w) 1 x = bank o x r b c l s w := by
  funext k
  rcases register_cases k with h | h | h | h | h | h | h | h <;> subst k <;> rfl

@[simp] theorem set_R {V : Type u} (o t r b c l s w x : V) :
    Store.set (bank o t r b c l s w) 2 x = bank o t x b c l s w := by
  funext k
  rcases register_cases k with h | h | h | h | h | h | h | h <;> subst k <;> rfl

@[simp] theorem set_B {V : Type u} (o t r b c l s w x : V) :
    Store.set (bank o t r b c l s w) 3 x = bank o t r x c l s w := by
  funext k
  rcases register_cases k with h | h | h | h | h | h | h | h <;> subst k <;> rfl

@[simp] theorem set_C {V : Type u} (o t r b c l s w x : V) :
    Store.set (bank o t r b c l s w) 4 x = bank o t r b x l s w := by
  funext k
  rcases register_cases k with h | h | h | h | h | h | h | h <;> subst k <;> rfl

@[simp] theorem set_L {V : Type u} (o t r b c l s w x : V) :
    Store.set (bank o t r b c l s w) 5 x = bank o t r b c x s w := by
  funext k
  rcases register_cases k with h | h | h | h | h | h | h | h <;> subst k <;> rfl

@[simp] theorem set_S {V : Type u} (o t r b c l s w x : V) :
    Store.set (bank o t r b c l s w) 6 x = bank o t r b c l x w := by
  funext k
  rcases register_cases k with h | h | h | h | h | h | h | h <;> subst k <;> rfl

@[simp] theorem set_W {V : Type u} (o t r b c l s w x : V) :
    Store.set (bank o t r b c l s w) 7 x = bank o t r b c l s x := by
  funext k
  rcases register_cases k with h | h | h | h | h | h | h | h <;> subst k <;> rfl

variable {Label : Type u} (label : Nat → Label)

/-- A two-site transfer block at original source addresses. -/
abbrev MoveAt (pc : Nat) (source target : Register) (finish : Nat)
    (execution : Program Register Label) : Prop :=
  execution (label pc) = .decNZ source (label finish) (label (pc + 1)) ∧
  execution (label (pc + 1)) = .inc target (label pc)

abbrev CopyAt (pc : Nat) (source first second : Register) (finish : Nat)
    (execution : Program Register Label) : Prop :=
  execution (label pc) = .decNZ source (label finish) (label (pc + 1)) ∧
  execution (label (pc + 1)) = .inc first (label (pc + 2)) ∧
  execution (label (pc + 2)) = .inc second (label pc)

abbrev UnpairAt (pc : Nat) (source : Register) (finish : Nat)
    (execution : Program Register Label) : Prop :=
  UnpairCode execution source 5 0 (fun i => label (pc + i.val)) (label finish)

abbrev PairAt (pc : Nat) (target : Register) (twice : Bool) (finish : Nat)
    (execution : Program Register Label) : Prop :=
  PairCode execution 0 1 5 (fun i => label (pc + i.val)) (label (pc + 7)) ∧
    if twice then CopyAt label (pc + 7) 0 target target finish execution
    else MoveAt label (pc + 7) 0 target finish execution

abbrev PushAt (pc : Nat) (source : Option Register) (finish : Nat)
    (execution : Program Register Label) : Prop :=
  MoveAt label pc 6 5 (pc + 2) execution ∧
  PairAt label (pc + 2) 6 false (if source.isSome then pc + 11 else finish) execution ∧
  match source with
  | none => True
  | some source => CopyAt label (pc + 11) source 5 1 (pc + 14) execution ∧
      MoveAt label (pc + 14) 5 source finish execution

abbrev StarAt (pc finish : Nat) (execution : Program Register Label) : Prop :=
  UnpairAt label pc 6 (pc + 8) execution ∧ PairAt label (pc + 8) 1 true finish execution

variable {label}

variable {execution : Program Register Label}

/-- Concrete pairing into the saved stack. All unaffected registers are retained. -/
theorem pair_stack {pc finish : Nat} (code : PairAt label pc 6 false finish execution)
    (t r b c l s w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c l s w⟩
      ⟨label finish, bank 0 0 r b c 0 (s + Cantor.pair t l) w⟩ := by
  have view : ThreeView (fun o t l => bank o t r b c l s w) 0 1 5 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_T, set_L]
  have core := Macros.pair code.1 _ view t l
  change Walk execution ⟨label pc, _⟩ ⟨label (pc + 7), _⟩ at core
  refine core.trans ?_
  have view : TwoView (fun o s => bank o 0 r b c 0 s w) 0 6 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_S]
  exact Macros.move code.2.1 code.2.2 _ view _ s

/-- Pairing followed by the genuine doubled transfer into the top register. -/
theorem pair_double {pc finish : Nat} (code : PairAt label pc 1 true finish execution)
    (t r b c l s w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c l s w⟩
      ⟨label finish, bank 0 (2 * Cantor.pair t l) r b c 0 s w⟩ := by
  have view : ThreeView (fun o t l => bank o t r b c l s w) 0 1 5 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_T, set_L]
  have core := Macros.pair code.1 _ view t l
  change Walk execution ⟨label pc, _⟩ ⟨label (pc + 7), _⟩ at core
  refine core.trans ?_
  have view : TwoView (fun o t => bank o t r b c 0 s w) 0 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_T]
  simpa only [Nat.zero_add] using Macros.double code.2.1 code.2.2.1 code.2.2.2 _ view _ 0

/-- Unpair the saved stack into its tail and left coordinate. -/
theorem unpair_stack {pc finish : Nat} (code : UnpairAt label pc 6 finish execution)
    (t r b c s w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c 0 s w⟩
      ⟨label finish, bank 0 t r b c (Cantor.unpair s).1 (Cantor.unpair s).2 w⟩ := by
  have view : ThreeView (fun s l o => bank o t r b c l s w) 6 5 0 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_L, set_S]
  exact Macros.unpair code _ view s

/-- Unpair the command stream into its tail and left coordinate. -/
theorem unpair_word {pc finish : Nat} (code : UnpairAt label pc 7 finish execution)
    (t r b c s w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c 0 s w⟩
      ⟨label finish, bank 0 t r b c (Cantor.unpair w).1 s (Cantor.unpair w).2⟩ := by
  have view : ThreeView (fun w l o => bank o t r b c l s w) 7 5 0 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_L, set_W]
  exact Macros.unpair code _ view w

/-- Push the old top onto the encoded saved stack and put zero on top. -/
theorem push_zero {pc finish : Nat} (code : PushAt label pc none finish execution)
    (t r b c s w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c 0 s w⟩
      ⟨label finish, bank 0 0 r b c 0 (Cantor.pair t s) w⟩ := by
  have view : TwoView (fun s l => bank 0 t r b c l s w) 6 5 := by
    constructor <;> intros <;> first | rfl | simp only [set_S, set_L]
  have save := Macros.move code.1.1 code.1.2 _ view s 0
  simp only [Nat.zero_add] at save
  refine save.trans ?_
  simpa only [Nat.zero_add] using pair_stack (finish := finish) code.2.1 t r b c s 0 w

/-- Push the value of register R, preserving that register. -/
theorem push_r {pc finish : Nat} (code : PushAt label pc (some 2) finish execution)
    (t r b c s w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c 0 s w⟩
      ⟨label finish, bank 0 r r b c 0 (Cantor.pair t s) w⟩ := by
  have saveCode : PushAt label pc none (pc + 11) execution := ⟨code.1, code.2.1, trivial⟩
  refine (push_zero saveCode t r b c s w).trans ?_
  have view : ThreeView (fun x l top => bank 0 top x b c l (Cantor.pair t s) w) 2 5 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_R, set_L, set_T]
  have copied := Macros.copy code.2.2.1.1 code.2.2.1.2.1 code.2.2.1.2.2 _ view r 0 0
  simp only [Nat.zero_add] at copied
  refine copied.trans ?_
  have view : TwoView (fun l y => bank 0 r y b c l (Cantor.pair t s) w) 5 2 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_R]
  simpa only [Nat.zero_add] using Macros.move code.2.2.2.1 code.2.2.2.2 _ view r 0

/-- Push the value of register B, preserving that register. -/
theorem push_b {pc finish : Nat} (code : PushAt label pc (some 3) finish execution)
    (t r b c s w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c 0 s w⟩
      ⟨label finish, bank 0 b r b c 0 (Cantor.pair t s) w⟩ := by
  have saveCode : PushAt label pc none (pc + 11) execution := ⟨code.1, code.2.1, trivial⟩
  refine (push_zero saveCode t r b c s w).trans ?_
  have view : ThreeView (fun x l top => bank 0 top r x c l (Cantor.pair t s) w) 3 5 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_B, set_L, set_T]
  have copied := Macros.copy code.2.2.1.1 code.2.2.1.2.1 code.2.2.1.2.2 _ view b 0 0
  simp only [Nat.zero_add] at copied
  refine copied.trans ?_
  have view : TwoView (fun l y => bank 0 b r y c l (Cantor.pair t s) w) 5 3 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_B]
  simpa only [Nat.zero_add] using Macros.move code.2.2.2.1 code.2.2.2.2 _ view b 0

/-- Push the value of register C, preserving that register. -/
theorem push_c {pc finish : Nat} (code : PushAt label pc (some 4) finish execution)
    (t r b c s w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c 0 s w⟩
      ⟨label finish, bank 0 c r b c 0 (Cantor.pair t s) w⟩ := by
  have saveCode : PushAt label pc none (pc + 11) execution := ⟨code.1, code.2.1, trivial⟩
  refine (push_zero saveCode t r b c s w).trans ?_
  have view : ThreeView (fun x l top => bank 0 top r b x l (Cantor.pair t s) w) 4 5 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_C, set_L, set_T]
  have copied := Macros.copy code.2.2.1.1 code.2.2.1.2.1 code.2.2.1.2.2 _ view c 0 0
  simp only [Nat.zero_add] at copied
  refine copied.trans ?_
  have view : TwoView (fun l y => bank 0 c r b y l (Cantor.pair t s) w) 5 4 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_C]
  simpa only [Nat.zero_add] using Macros.move code.2.2.2.1 code.2.2.2.2 _ view c 0

/-- A postfix application pops one saved operand and computes the doubled
Cantor code, clearing both scratch registers. -/
theorem star {pc finish : Nat} (code : StarAt label pc finish execution)
    (t r b c operand tail w : Nat) :
    Walk execution ⟨label pc, bank 0 t r b c 0 (Cantor.pair operand tail) w⟩
      ⟨label finish, bank 0 (2 * Cantor.pair t operand) r b c 0 tail w⟩ := by
  have pop := unpair_stack code.1 t r b c (Cantor.pair operand tail) w
  rw [Cantor.unpair_pair] at pop
  exact pop.trans (pair_double code.2 t r b c operand tail w)

end OpenTuring.RegisterMachine.CantorStack
