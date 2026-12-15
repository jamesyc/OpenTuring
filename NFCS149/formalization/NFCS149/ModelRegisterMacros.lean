module

public import NFCS149.RegisterMacros
public import OpenTuring.RegisterMachine.ModelMacros.Cantor

/-! Actual NFCS149 macro locations over arbitrary PA models. The finite
instruction certificates are the same certificates used by native execution.
Register values range over the entire arithmetic model.
-/

@[expose] public section
namespace NFCS149.ModelRegisterMacros

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine
open OpenTuring.FirstOrder
open OpenTuring.RegisterMachine.ModelMacros
open NFCS149.RegisterProgram
open NFCS149.RegisterMacros (label PairAt UnpairAt MoveAt CopyAt PushAt StarAt)

export CantorStack (bank set_O set_T set_R set_B set_C set_L set_S set_W)

/-- Definability is exposed at the physical register-file boundary. -/
theorem bank_defined {A : Type} [L_arith.Structure A] {n : Nat}
    {o t r b c l s w : (Fin n → A) → A}
    (ho : FiniteDefinableFunction L_arith A o)
    (ht : FiniteDefinableFunction L_arith A t)
    (hr : FiniteDefinableFunction L_arith A r)
    (hb : FiniteDefinableFunction L_arith A b)
    (hc : FiniteDefinableFunction L_arith A c)
    (hl : FiniteDefinableFunction L_arith A l)
    (hs : FiniteDefinableFunction L_arith A s)
    (hw : FiniteDefinableFunction L_arith A w) :
    ∀ k, FiniteDefinableFunction L_arith A
      (fun xs => bank (o xs) (t xs) (r xs) (b xs) (c xs) (l xs) (s xs) (w xs) k) := by
  intro k
  rcases RegisterBank.register_cases k with h | h | h | h | h | h | h | h <;> subst k
  · exact ho
  · exact ht
  · exact hr
  · exact hb
  · exact hc
  · exact hl
  · exact hs
  · exact hw

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
variable {execution : Program Register Label}
include hPA
local notation "𝟘" => zeroA A
local infixl:65 " +ₐ " => addA A

theorem pair_stack {pc finish : Nat} (code : PairAt pc 6 false finish execution)
    (t r b c l s w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c l s w⟩
      ⟨label finish, bank 𝟘 𝟘 r b c 𝟘 (s +ₐ pairC A t l) w⟩ := by
  have view : ThreeView (fun o t l => bank o t r b c l s w) 0 1 5 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_T, set_L]
  have core := ModelMacros.pair hPA code.1 _ view t l
  change Continuation execution ⟨label pc, _⟩ ⟨label (pc + 7), _⟩ at core
  refine core.trans hPA ?_
  have view : TwoView (fun o s => bank o 𝟘 r b c 𝟘 s w) 0 6 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_S]
  exact ModelMacros.move hPA code.2.1 code.2.2 _ view _ s

theorem pair_double {pc finish : Nat} (code : PairAt pc 1 true finish execution)
    (t r b c l s w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c l s w⟩
      ⟨label finish, bank 𝟘 (pairC A t l +ₐ pairC A t l) r b c 𝟘 s w⟩ := by
  have view : ThreeView (fun o t l => bank o t r b c l s w) 0 1 5 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_T, set_L]
  have core := ModelMacros.pair hPA code.1 _ view t l
  change Continuation execution ⟨label pc, _⟩ ⟨label (pc + 7), _⟩ at core
  refine core.trans hPA ?_
  have view : TwoView (fun o t => bank o t r b c 𝟘 s w) 0 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_T]
  simpa only [pa_zero_add hPA] using
    ModelMacros.double hPA code.2.1 code.2.2.1 code.2.2.2 _ view _ 𝟘

theorem unpair_stack {pc finish : Nat} (code : UnpairAt pc 6 finish execution)
    (t r b c s w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c 𝟘 s w⟩
      ⟨label finish, bank 𝟘 t r b c (fstC A s) (sndC A s) w⟩ := by
  have view : ThreeView (fun s l o => bank o t r b c l s w) 6 5 0 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_L, set_S]
  unfold UnpairAt at code
  exact ModelMacros.unpair hPA code _ view s

theorem unpair_word {pc finish : Nat} (code : UnpairAt pc 7 finish execution)
    (t r b c s w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c 𝟘 s w⟩
      ⟨label finish, bank 𝟘 t r b c (fstC A w) s (sndC A w)⟩ := by
  have view : ThreeView (fun w l o => bank o t r b c l s w) 7 5 0 := by
    constructor <;> intros <;> first | rfl | simp only [set_O, set_L, set_W]
  unfold UnpairAt at code
  exact ModelMacros.unpair hPA code _ view w

theorem push_zero {pc finish : Nat} (code : PushAt pc none finish execution)
    (t r b c s w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c 𝟘 s w⟩
      ⟨label finish, bank 𝟘 𝟘 r b c 𝟘 (pairC A t s) w⟩ := by
  have view : TwoView (fun s l => bank 𝟘 t r b c l s w) 6 5 := by
    constructor <;> intros <;> first | rfl | simp only [set_S, set_L]
  have saved := ModelMacros.move hPA code.1.1 code.1.2 _ view s 𝟘
  simp only [pa_zero_add hPA] at saved
  refine saved.trans hPA ?_
  simpa only [pa_zero_add hPA] using
    pair_stack hPA (finish := finish) code.2.1 t r b c s 𝟘 w

theorem push_r {pc finish : Nat} (code : PushAt pc (some 2) finish execution)
    (t r b c s w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c 𝟘 s w⟩
      ⟨label finish, bank 𝟘 r r b c 𝟘 (pairC A t s) w⟩ := by
  have saveCode : PushAt pc none (pc + 11) execution := ⟨code.1, code.2.1, trivial⟩
  refine (push_zero hPA saveCode t r b c s w).trans hPA ?_
  have view : ThreeView (fun x l top => bank 𝟘 top x b c l (pairC A t s) w) 2 5 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_R, set_L, set_T]
  have copied := ModelMacros.copy hPA code.2.2.1.1 code.2.2.1.2.1 code.2.2.1.2.2 _ view r 𝟘 𝟘
  simp only [pa_zero_add hPA] at copied
  refine copied.trans hPA ?_
  have view : TwoView (fun l r' => bank 𝟘 r r' b c l (pairC A t s) w) 5 2 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_R]
  simpa only [pa_zero_add hPA] using ModelMacros.move hPA code.2.2.2.1 code.2.2.2.2 _ view r 𝟘

theorem push_b {pc finish : Nat} (code : PushAt pc (some 3) finish execution)
    (t r b c s w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c 𝟘 s w⟩
      ⟨label finish, bank 𝟘 b r b c 𝟘 (pairC A t s) w⟩ := by
  have saveCode : PushAt pc none (pc + 11) execution := ⟨code.1, code.2.1, trivial⟩
  refine (push_zero hPA saveCode t r b c s w).trans hPA ?_
  have view : ThreeView (fun x l top => bank 𝟘 top r x c l (pairC A t s) w) 3 5 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_B, set_L, set_T]
  have copied := ModelMacros.copy hPA code.2.2.1.1 code.2.2.1.2.1 code.2.2.1.2.2 _ view b 𝟘 𝟘
  simp only [pa_zero_add hPA] at copied
  refine copied.trans hPA ?_
  have view : TwoView (fun l b' => bank 𝟘 b r b' c l (pairC A t s) w) 5 3 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_B]
  simpa only [pa_zero_add hPA] using ModelMacros.move hPA code.2.2.2.1 code.2.2.2.2 _ view b 𝟘

theorem push_c {pc finish : Nat} (code : PushAt pc (some 4) finish execution)
    (t r b c s w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c 𝟘 s w⟩
      ⟨label finish, bank 𝟘 c r b c 𝟘 (pairC A t s) w⟩ := by
  have saveCode : PushAt pc none (pc + 11) execution := ⟨code.1, code.2.1, trivial⟩
  refine (push_zero hPA saveCode t r b c s w).trans hPA ?_
  have view : ThreeView (fun x l top => bank 𝟘 top r b x l (pairC A t s) w) 4 5 1 := by
    constructor <;> intros <;> first | rfl | simp only [set_C, set_L, set_T]
  have copied := ModelMacros.copy hPA code.2.2.1.1 code.2.2.1.2.1 code.2.2.1.2.2 _ view c 𝟘 𝟘
  simp only [pa_zero_add hPA] at copied
  refine copied.trans hPA ?_
  have view : TwoView (fun l c' => bank 𝟘 c r b c' l (pairC A t s) w) 5 4 := by
    constructor <;> intros <;> first | rfl | simp only [set_L, set_C]
  simpa only [pa_zero_add hPA] using ModelMacros.move hPA code.2.2.2.1 code.2.2.2.2 _ view c 𝟘

/-- The numerical application's two copies of the Cantor code. -/
noncomputable def doubledPair (x y : A) : A := pairC A x y +ₐ pairC A x y

theorem star {pc finish : Nat} (code : StarAt pc finish execution)
    (t r b c operand rest w : A) :
    Continuation execution ⟨label pc, bank 𝟘 t r b c 𝟘 (pairC A operand rest) w⟩
      ⟨label finish, bank 𝟘 (doubledPair t operand) r b c 𝟘 rest w⟩ := by
  have unpaired := unpair_stack hPA code.1 t r b c (pairC A operand rest) w
  rw [pa_fstC_pairC hPA, pa_sndC_pairC hPA] at unpaired
  exact unpaired.trans hPA (pair_double hPA code.2 t r b c operand rest w)

end NFCS149.ModelRegisterMacros
