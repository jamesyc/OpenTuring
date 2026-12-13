module
public import I0_387.Arithmetic.Schedule387
public import I0_387.Arithmetic.Equality
public import I0_387.Arithmetic.SourceMacros
public import I0_387.Arithmetic.SourceHooks
import all Init.Data.Array.Basic
import all Init.Data.Array.Set
import all Init.Data.Nat.Control
import all Init.Data.Char.Basic
import all Init.Prelude


@[expose] public section

/-! The four non-AX handlers, assembled from shared source letters and
counter macros. Their results are uniform in every register-bank value. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Closed)
open I0_387.SourceControl (sourceStep)
open I0_387.Source.CounterMacros (Glyph glyph alphabet)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open OpenTuring.Search.CounterExpressions (modelTag)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
attribute [local irreducible] Seen At sourceStep bank modelTag
set_option maxRecDepth 10000

private theorem drop_letter : sourceLetterCheck 'b' 1384 16 = true := by decide +kernel
private theorem probe_letter : sourceLetterCheck 'a' 352 360 = true := by decide +kernel
private theorem implication_letter : sourceLetterCheck 'i' 360 184 = true := by decide +kernel
private theorem commit_letter : sourceLetterCheck 'a' 376 16 = true := by decide +kernel

theorem Seen.drop_bank {nodes start} (base : Store V) (top tail a b c : V)
    (here : Seen sourceStep nodes start Handler.drop.site (bank base top tail a b c))
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes)) :
    Seen sourceStep nodes start fresh (bank base b (cantor top tail) a b c) := by
  have ran := here.source_letter closed (by decide : 'b' ∈ alphabet.toList)
    (by rfl : glyph 'b' = some (.param 5)) drop_letter
  rw [(parameter_bank base top tail a b c).2.1] at ran
  exact ran

theorem Seen.mp_bank {nodes start} (base : Store V) (top tail a b c : V)
    (here : Seen sourceStep nodes start Handler.mp.site (bank base top tail a b c))
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes)) :
    Seen sourceStep nodes start fresh
      (if b = modelTag 4 0 top a then bank base a (cantor 0 tail) a 0 c else bank base 0 tail a 0 c) := by
  have first := here.source_letter closed (by decide : 'a' ∈ alphabet.toList)
    (by rfl : glyph 'a' = some (.param 4)) probe_letter
  rw [(parameter_bank base top tail a b c).1] at first
  have implication := first.source_letter closed (by decide : 'i' ∈ alphabet.toList)
    (by rfl : glyph 'i' = some (.binary 0)) implication_letter
  rw [binary_bank base a top tail a b c 0] at implication
  let probe := modelTag 4 0 top a
  let staged := OpenTuring.Store.set (OpenTuring.Store.set (bank base probe tail a b c) 1 0) 6 probe
  have loaded : Seen sourceStep nodes start 372 staged := by
    have out := implication.move closed
      (by decide +kernel : Observes (transferCode 1 6) sourceStep (sites [184,185,372]) 3) (by decide)
    simpa [staged,probe,sites,bank] using out
  have compared := loaded.equality closed
    (by decide +kernel : Observes (equalityCode 5 6) sourceStep
      (sites [372,1492,1494,1495,374,1500,376,16]) 8) (by decide)
  have test : staged 5 = staged 6 ↔ b = probe := by simp [staged,OpenTuring.Store.set,bank]
  have clean : equalityClear 5 6 staged = bank base 0 tail a 0 c := by
    funext i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩ <;> simp [equalityClear,staged,OpenTuring.Store.set,bank]
  simp only [test,clean] at compared
  by_cases hit : b = probe
  · rw [ite_eq_left hit] at compared
    have committed := compared.source_letter closed (by decide : 'a' ∈ alphabet.toList)
      (by rfl : glyph 'a' = some (.param 4)) commit_letter
    rw [(parameter_bank base 0 tail a 0 c).1] at committed
    change b = modelTag 4 0 top a at hit
    simpa only [fresh,ite_eq_left hit] using committed
  · have miss : b ≠ modelTag 4 0 top a := hit
    simpa [fresh,sites,probe,miss] using compared

theorem Seen.nip_bank {nodes start} (base : Store V) (top tail a b c : V)
    (here : Seen sourceStep nodes start Handler.nip.site (bank base top tail a b c))
    (closed : Closed sourceStep I0_387.physicalStep (fun n => n ∈ nodes)) :
    if b = 1 then Stops start else
      Seen sourceStep nodes start fresh (bank base top (cantorRight tail) a (cantorLeft tail) c) := by
  have sc := step_closed closed
  let marked := OpenTuring.Store.set (bank base top tail a b c) 6 1
  have bump := here.increment sc
    (by decide +kernel : sourceStep Handler.nip.site = some (.inc 6 11049))
  have markedAt : Seen sourceStep nodes start 44196 marked := by
    have out := Seen.congr (by decide +kernel : sourceStep 11049 = sourceStep 44196) bump
    simpa only [bank,zero_add] using out
  have compared := markedAt.equality sc
    (by decide +kernel : Observes (equalityCode 5 6) sourceStep
      (sites [44196,176788,176790,176791,44198,176796,5525,22104]) 8) (by decide)
  have test : marked 5 = marked 6 ↔ b = 1 := by simp [marked,bank]
  have clean : equalityClear 5 6 marked = bank base top tail a 0 c := by
    funext i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩ <;> simp [equalityClear,marked,OpenTuring.Store.set,bank]
  simp only [test,clean] at compared
  by_cases hit : b = 1
  · rw [ite_eq_left hit] at compared ⊢
    exact compared.stop closed (by decide +kernel : sourceStep 5525 = some .halt)
  · rw [ite_eq_right hit] at compared ⊢
    have read := compared.read .pop sc (by simp [bank]) (by simp [bank])
    have result : readFields Reader.pop.source Reader.pop.destination (bank base top tail a 0 c) =
        bank base top (cantorRight tail) a (cantorLeft tail) c := by
      funext i
      rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩ <;>
        simp [readFields,Reader.source,Reader.destination,OpenTuring.Store.set,bank]
    exact result ▸ read

theorem Seen.extra_command {nodes start} (base : Store V) (top tail a b : V)
    (here : Seen sourceStep nodes start Handler.extra.site (bank base top tail a b 0))
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes)) :
    Seen sourceStep nodes start fresh
      (bank base (I0_387.Source.revised.rank.code SymbolicCodes.modelOps)
        (cantor (I0_387.Source.choice.code SymbolicCodes.modelOps) (cantor top tail)) 0 0 0) := by
  have first := here.erase closed
    (by decide +kernel : Observes (drainCode 4) sourceStep (sites [88360,44181]) 2)
  have second := first.erase (site := sites [44181,706912]) closed
    (by decide +kernel : Observes (drainCode 5) sourceStep (sites [44181,706912]) 2)
  have cleared : OpenTuring.Store.set (OpenTuring.Store.set (bank base top tail a b 0) 4 0) 5 0 = bank base top tail 0 0 0 := by
    funext i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩ <;> simp [bank,OpenTuring.Store.set]
  rw [cleared] at second
  exact Seen.extra_bank closed base top tail second

end I0_387Native.Program
