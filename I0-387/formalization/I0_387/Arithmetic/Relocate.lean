module
public import I0_387.Arithmetic.Letters
public import I0_387.Arithmetic.Compose
public import I0_387.Source.WordLink
@[expose] public section

/-! Link a shared operator template to its actual address in the 511-letter
EXTRA block. The compiler's local labels are relocated arithmetically;
all register-loop proofs remain uniform in their model-valued inputs. -/
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Instr successors)
open I0_387.SourceControl
open I0_387.Source.CounterMacros (start located)
open I0_387.MacroProgram (compiled_bounds Label Targets)

private theorem relocated_row {i next c entry rows pc op}
    (temp : template i = some (entry,rows))
    (compiled : I0_387.MacroProgram.compile c = some (entry,rows))
    (cont : I0_387.SourceControl.entry (i+1) = some next) (row : I0_387.Source.CounterMacros.code c pc = some op) :
    sourceStep (located i next pc) = (match op with
      | .inc r j => some (.inc r (located i next j))
      | .dec r b a => some (.dec r (located i next b) (located i next a))
      | .halt => none) := by
  simp [I0_387.Source.CounterMacros.code,compiled] at row
  have size := (compiled_bounds compiled).2.1
  have inRows : pc < rows.size := by
    by_contra outside
    rw [Array.getElem?_eq_none (by omega)] at row
    contradiction
  have localBound : pc < 63 := lt_of_lt_of_le inRows size
  have place : located i next pc = base+64*i+pc := by
    simp [located,I0_387.MacroProgram.exit,show pc ≠ 63 by omega]
  have high : base ≤ base+64*i+pc := by omega
  have div : (base+64*i+pc-base)/64 = i := by omega
  have remn : (base+64*i+pc-base)%64 = pc := by omega
  have norm (j : Nat) :
      (if j = I0_387.MacroProgram.exit then I0_387.SourceControl.entry (i+1)
        else some (base+64*i+j)) = some (located i next j) := by
    by_cases hj : j = I0_387.MacroProgram.exit <;> simp [hj,cont,located]
  rw [place]
  cases op <;> simp [sourceStep,observe,high,wordStep,div,remn,temp,row,norm]

def localGraph (i next : Nat) := graph (List.range 64) (located i next)

theorem source_link {i next c entry rows}
    (temp : template i = some (entry,rows))
    (compiled : I0_387.MacroProgram.compile c = some (entry,rows))
    (cont : I0_387.SourceControl.entry (i+1) = some next) :
    StepClosed (I0_387.Source.CounterMacros.code c) sourceStep (fun n => n ∈ localGraph i next) := by
  obtain ⟨_,size,safe⟩ := compiled_bounds compiled
  have target {a op} (row : I0_387.Source.CounterMacros.code c a = some op) :
      Targets rows.size op := safe a op (by simpa [I0_387.Source.CounterMacros.code,compiled] using row)
  apply graph_closed
  · intro a _ r b row
    refine ⟨relocated_row temp compiled cont row,?_⟩
    exact List.mem_range.mpr (Label.lt_64 (target row) size)
  · intro a _ r b c row
    refine ⟨relocated_row temp compiled cont row,?_⟩
    have both := target row
    exact ⟨List.mem_range.mpr (both.1.lt_64 size),List.mem_range.mpr (both.2.lt_64 size)⟩

open I0_387Native.Physical
open I0_387.Source.CounterMacros (Glyph glyph checks)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem At.relocated_letter {nodes : List (Nat × Nat)}
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} {i next c entry rows pc g s}
    (temp : template i = some (entry,rows))
    (compiled : I0_387.MacroProgram.compile c = some (entry,rows))
    (cont : I0_387.SourceControl.entry (i+1) = some next)
    (here : At nodes begin (located i next pc) s) (bound : pc < 64)
    (checked : checks c) (entryAt : start c = some pc) (desc : glyph c = some g) :
    At nodes begin next (g.atoms.foldl effect s) := by
  have localHere : At (compose (localGraph i next) nodes) begin pc s :=
    at_graph.mpr ⟨List.mem_range.mpr bound,here⟩
  have linked := compose_closed (source_link temp compiled cont) closed
  have done := localHere.letter linked checked entryAt desc
  have out := (at_graph.mp done).2
  simpa only [located,I0_387.MacroProgram.exit,ite_true] using out

end I0_387Native.Program
