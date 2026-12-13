module
public import I0_387.Arithmetic.Letters
public import I0_387.Arithmetic.Compose
public import I0_387.Source.WordLink
import all Init.Data.Array.Basic
import all Init.Data.Array.Set
import all Init.Data.Nat.Control
import all Init.Data.Char.Basic
import all Init.Prelude

@[expose] public section

/-! Link a shared operator template to its actual address in the 511-letter
EXTRA block. The compiler's local labels are relocated arithmetically;
all register-loop proofs remain uniform in their model-valued inputs. -/
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Instr successors)
open I0_387.SourceControl
open I0_387.Source.CounterMacros (alphabet start located compiled_size)

def smallTargets : Option (Instr Nat Nat) → Bool
  | none | some .halt => true
  | some (.inc _ next) => next < 64
  | some (.dec _ no yes) => yes < 64 && no < 64

set_option maxHeartbeats 10000000 in
private theorem local_targets : ∀ i : Fin 23, ∀ pc : Fin 63,
    smallTargets (I0_387.Source.CounterMacros.code alphabet[i.val]! pc.val) = true := by decide +kernel

theorem start_small {c pc} (supported : c ∈ alphabet.toList) (entryAt : start c = some pc) : pc < 63 := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp supported
  have spelling : alphabet[i]! = c := by
    simpa [getElem!_pos,show i < alphabet.size from hi] using eq
  have small : ∀ i : Fin 23, (start alphabet[i.val]!).getD 63 < 63 := by decide +kernel
  have bound := small ⟨i,hi⟩
  rw [spelling,entryAt] at bound
  exact bound

private theorem targets_bound {c pc op} (supported : c ∈ alphabet.toList)
    (row : I0_387.Source.CounterMacros.code c pc = some op) : smallTargets (some op) = true := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp supported
  have spelling : alphabet[i]! = c := by
    simpa [getElem!_pos,show i < alphabet.size from hi] using eq
  cases compiler : I0_387.MacroProgram.compile c with
  | none => simp [I0_387.Source.CounterMacros.code,compiler] at row
  | some tpl =>
    obtain ⟨entry,rows⟩ := tpl
    have localRow : rows[pc]? = some op := by simpa [I0_387.Source.CounterMacros.code,compiler] using row
    have before : pc < 63 := by
      have lim := compiled_size compiler
      have size : pc < rows.size := by
        by_contra outside
        rw [Array.getElem?_eq_none (by omega)] at localRow
        contradiction
      exact lt_of_lt_of_le size lim
    have safe := local_targets ⟨i,hi⟩ ⟨pc,before⟩
    simpa [spelling,row] using safe

private theorem relocated_row {i next c entry rows pc op}
    (temp : template i = some (entry,rows))
    (compiled : I0_387.MacroProgram.compile c = some (entry,rows))
    (cont : I0_387.SourceControl.entry (i+1) = some next) (row : I0_387.Source.CounterMacros.code c pc = some op) :
    sourceStep (located i next pc) = (match op with
      | .inc r j => some (.inc r (located i next j))
      | .dec r b a => some (.dec r (located i next b) (located i next a))
      | .halt => none) := by
  simp [I0_387.Source.CounterMacros.code,compiled] at row
  have size := compiled_size compiled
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

theorem source_link {i next c entry rows} (supported : c ∈ alphabet.toList)
    (temp : template i = some (entry,rows))
    (compiled : I0_387.MacroProgram.compile c = some (entry,rows))
    (cont : I0_387.SourceControl.entry (i+1) = some next) :
    StepClosed (I0_387.Source.CounterMacros.code c) sourceStep (fun n => n ∈ localGraph i next) := by
  apply graph_closed
  · intro a _ r b row
    refine ⟨relocated_row temp compiled cont row,?_⟩
    simpa [smallTargets] using targets_bound supported row
  · intro a _ r b c row
    refine ⟨relocated_row temp compiled cont row,?_⟩
    simpa [smallTargets] using targets_bound supported row

open I0_387Native.Physical
open I0_387.Source.CounterMacros (Glyph glyph checks)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem At.relocated_letter {nodes : List (Nat × Nat)}
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} {i next c entry rows pc g s}
    (supported : c ∈ alphabet.toList) (temp : template i = some (entry,rows))
    (compiled : I0_387.MacroProgram.compile c = some (entry,rows))
    (cont : I0_387.SourceControl.entry (i+1) = some next)
    (here : At nodes begin (located i next pc) s) (bound : pc < 64)
    (checked : checks c) (entryAt : start c = some pc) (desc : glyph c = some g) :
    At nodes begin next (g.atoms.foldl effect s) := by
  have localHere : At (compose (localGraph i next) nodes) begin pc s :=
    at_graph.mpr ⟨List.mem_range.mpr bound,here⟩
  have linked := compose_closed (source_link supported temp compiled cont) closed
  have done := localHere.letter linked checked entryAt desc
  have out := (at_graph.mp done).2
  simpa only [located,I0_387.MacroProgram.exit,ite_true] using out

end I0_387Native.Program
