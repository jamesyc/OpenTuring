module
public import I0_387.Arithmetic.SourceMacros
public import I0_387.Arithmetic.SourceHooks
public import I0_387.Arithmetic.Reader387
public import I0_387.Arithmetic.AXFinish
public import I0_387.Arithmetic.ProofCommands
import all Init.Data.Array.Basic
import all Init.Data.Array.Set
import all Init.Data.Nat.Control
import all Init.Data.Char.Basic
import all Init.Prelude


@[expose] public section

/-! The complete AX handler: generalization header, two argument reads,
the exact reordered constructor word, and both freshness guards. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native.Program
open I0_387 I0_387.Source
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open I0_387.SourceControl (sourceStep)
open CounterMacros (Glyph glyph alphabet)
open OpenTuring.Search.CounterExpressions (modelTag)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
private theorem axConstructors_eq : axConstructors (V := V) =
    NativeRules.constructors (OpenTuring.Calculus.TaggedExpressions.modelCodes (V := V) 4) := by
  simp only [axConstructors,NativeRules.constructors,OpenTuring.Calculus.TaggedExpressions.modelCodes,Nat.cast_one]

attribute [local irreducible] Seen At sourceStep modelTag

set_option maxRecDepth 10000
private theorem letter_a : sourceLetterCheck 'a' 11309568 11309576 = true := by decide +kernel
private theorem letter_b : sourceLetterCheck 'b' 11309576 11309584 = true := by decide +kernel
private theorem letter_u : sourceLetterCheck 'u' 11309584 2827400 = true := by decide +kernel
private theorem letter_c : sourceLetterCheck 'c' 11309632 2827412 = true := by decide +kernel
private theorem letter_0 : sourceLetterCheck '0' 2827412 1413708 = true := by decide +kernel

private def argumentSite := sites [1413708,11309672,22619346,11309674,11309675,1413710,1413711,353428,353429,11309760]
private theorem argument_rows : ReaderRows sourceStep argumentSite 8 1 := by decide +kernel

private theorem Seen.ax_header {nodes : List (Nat × Nat)} {begin : V}
    (base : Store V) (top stack a b c : V)
    (here : Seen sourceStep nodes begin 11309568 (bank base top stack a b c))
    (closed : StepClosed sourceStep physicalStep (fun n => n ∈ nodes)) :
    Seen sourceStep nodes begin 2827400
      (bank base (modelTag 4 2 a b) (cantor top stack) a b c) := by
  have first := here.source_letter closed (c := 'a') (g := .param 4)
    (by decide) (by decide) letter_a
  rw [(parameter_bank base top stack a b c).1] at first
  have second := first.source_letter closed (c := 'b') (g := .param 5)
    (by decide) (by decide) letter_b
  rw [(parameter_bank base a (cantor top stack) a b c).2.1] at second
  have third := second.source_letter closed (c := 'u') (g := .binary 2)
    (by decide) (by decide) letter_u
  rwa [binary_bank] at third

private theorem Seen.ax_prepare {nodes : List (Nat × Nat)} {begin : V}
    (base : Store V) (top stack a b c y x rest : V)
    (here : Seen sourceStep nodes begin 11309568
      (bank (OpenTuring.Store.set base 8 (cantor y (cantor x rest))) top stack a b c))
    (closed : StepClosed sourceStep physicalStep (fun n => n ∈ nodes)) :
    Seen sourceStep nodes begin Source.AXSites.entry
      (bank (OpenTuring.Store.set base 8 rest) x (cantor c (cantor (modelTag 4 2 a b) (cantor top stack))) a (b+y) c) := by
  let initial := OpenTuring.Store.set base 8 (cantor y (cantor x rest))
  let middle := OpenTuring.Store.set base 8 (cantor x rest)
  let final := OpenTuring.Store.set base 8 rest
  let general := modelTag 4 2 a b
  let saved := cantor top stack
  have header := here.ax_header initial top stack a b c closed
  have reader := header.read .axiomInput closed rfl rfl
  have readEq : readFields 8 5 (bank initial general saved a b c) = bank middle general saved a (b+y) c := by
    funext i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [readFields,initial,middle,bank,OpenTuring.Store.set,cantorLeft_pair,cantorRight_pair]
  have loaded : Seen sourceStep nodes begin 11309632 (bank middle general saved a (b+y) c) :=
    readEq ▸ reader
  have mode := loaded.source_letter closed (c := 'c') (g := .param 3)
    (by decide) (by decide) letter_c
  rw [(parameter_bank middle general saved a (b+y) c).2.2] at mode
  have zero := mode.source_letter closed (c := '0') (g := .number 0)
    (by decide) (by decide) letter_0
  rw [numeric_bank,Nat.cast_zero] at zero
  have argument := zero.read_layout closed argument_rows (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl
  have argumentEq : readFields 8 1 (bank middle 0 (cantor c (cantor general saved)) a (b+y) c) =
      bank final x (cantor c (cantor general saved)) a (b+y) c := by
    funext i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [readFields,middle,final,bank,OpenTuring.Store.set,cantorLeft_pair,cantorRight_pair]
  exact argumentEq ▸ argument

/-- Exact command-level register result for arbitrary internally coded
arguments and an arbitrary remaining candidate stream. -/
theorem Seen.ax_command {nodes : List (Nat × Nat)} {begin : V}
    (base : Store V) (top stack a b c y x rest : V)
    (here : Seen sourceStep nodes begin 11309568
      (bank (OpenTuring.Store.set base 8 (cantor y (cantor x rest))) top stack a b c))
    (closed : StepClosed sourceStep physicalStep (fun n => n ∈ nodes)) :
    Seen sourceStep nodes begin 16
      (bank (OpenTuring.Store.set base 8 rest)
        (if c = a ∨ c = b+y then 0 else AX.newBundle axConstructors (AX.factors axConstructors a (b+y) c))
        ((AX.reorder (AX.heads axConstructors a (b+y) c x)).foldr cantor
          (cantor (modelTag 4 2 a b) (cantor top stack))) 0 0 0) := by
  have prepared := here.ax_prepare base top stack a b c y x rest closed
  have built := prepared.ax_bank closed (OpenTuring.Store.set base 8 rest) a (b+y) c x
    (cantor (modelTag 4 2 a b) (cantor top stack))
  exact built.ax_finish (OpenTuring.Store.set base 8 rest) _ _ a (b+y) c closed

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem Seen.ax_result {nodes : List (Nat × Nat)} {begin : V}
    (base : Store V) (top stack a b c y x rest : V)
    (here : Seen sourceStep nodes begin 11309568
      (bank (OpenTuring.Store.set base 8 (cantor y (cantor x rest))) top stack a b c))
    (closed : StepClosed sourceStep physicalStep (fun n => n ∈ nodes)) :
    let result := ProofCommands.axioms CalculusConfig.revised c y x ⟨top,stack,a,b⟩
    Seen sourceStep nodes begin 16 (bank (OpenTuring.Store.set base 8 rest) result.top result.stack 0 0 0) := by
  dsimp only [ProofCommands.axioms,ProofCommands.axiomEncoding,CodedAX.presentation,axHeads,axGuard]
  simp only [ite_eq_left (show CalculusConfig.revised.order = true from rfl)]
  simpa only [axConstructors_eq] using here.ax_command base top stack a b c y x rest closed

end I0_387Native.Program
