module
public import I0_387.Arithmetic.Global
public import I0_387.Arithmetic.Prefix
public import I0_387.Arithmetic.SourceHooks

@[expose] public section

/-! The blank prefix enters candidate seven after executing the initial
EXTRA packet. The short register prefix is checked once; EXTRA itself is
proved symbolically for arbitrary model values. -/
namespace I0_387Native.Program
open I0_387 I0_387.Source I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private def beforeExtra : List Nat := [7,0,0,0,0,0,0,0,0]

set_option maxRecDepth 12000 in
private theorem prefix_run : SourceBoot.execute SourceControl.sourceStep 56 (77,SourceBoot.joined) =
    some (22091,beforeExtra) := by decide +kernel

private theorem extra_alias : SourceControl.sourceStep 22091 =
    SourceControl.sourceStep SourceControl.extraEntry := by decide +kernel

noncomputable def initialBase (n : V) : Store V := fun i => if i = 0 then n else 0

private theorem initial_bank : readStandard (V := V) beforeExtra = bank (initialBase 7) 0 0 0 0 0 := by
  funext i
  rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [readStandard,SourceBoot.read,beforeExtra,bank,initialBase,List.getD]

attribute [local irreducible] At Seen sourceNodes bank snapshot Named.code SymbolicCodes.modelOps revised choice

/-- Actual first scheduler boundary, with counter seven and the two fixed
axioms supplied by the literal revised EXTRA word. -/
theorem initial_seen : Seen SourceControl.sourceStep sourceNodes (0 : V) 16
    (bank (initialBase 7) (revised.rank.code SymbolicCodes.modelOps)
      (cantor (choice.code SymbolicCodes.modelOps) 0) 0 0 0) := by
  have here : At sourceNodes (0 : V) 77 (readStandard SourceBoot.joined) := joined_at
  have before := At.standard_prefix (c := (77,SourceBoot.joined))
    (d := (22091,beforeExtra)) (n := 56) source_steps here prefix_run
  have atExtra := before.seen.congr extra_alias
  rw [initial_bank] at atExtra
  have finish := atExtra.extra_bank source_steps (initialBase 7) 0 0
  simpa only [cantor_zero] using finish

end I0_387Native.Program
