module
public import I0_387.Arithmetic.Stack
public import I0_387.Arithmetic.Alias
public import I0_387.Source.MacroReturn
public import I0_387.SourceControl
public import I0_387.Source.WordLink

@[expose] public section

/-! Link a finite macro to a source address and its return observation.
The resulting arithmetic execution works for every model-valued store. -/
namespace I0_387Native.Program
open I0_387
open OpenTuring.RegisterMachine.Observable (Program)
open I0_387.Source.CounterMacros (start glyph alphabet membership_properties checks)
open I0_387Native.Physical

theorem return_relation {p q : Program Nat Nat} {exit finish first entry fuel}
    (boundary : p exit = none)
    (checked : OpenTuring.Verification.Worklist.check (returnEdges p q exit finish) fuel (entry,first) = true) :
    ∃ ns : List (Nat × Nat), StepClosed p q (fun n => n ∈ ns) ∧ (entry,first) ∈ ns ∧
      ∀ last, (exit,last) ∈ ns → q last = q finish := by
  obtain ⟨ns,closed,initial⟩ := OpenTuring.Verification.Worklist.check_sound checked
  refine ⟨ns,?_,initial,?_⟩
  · rintro ⟨a,b⟩ member op row live
    have before : a ≠ exit := by
      intro eq
      subst a
      rw [boundary] at row
      contradiction
    obtain ⟨next,matched,inside⟩ := closed (a,b) member
    exact ⟨next,by simpa [returnEdges,before] using matched,inside⟩
  · intro last member
    obtain ⟨next,matched,_⟩ := closed (exit,last) member
    by_cases eq : q last = q finish
    · exact eq
    · simp [returnEdges,eq] at matched

private theorem code_exit (c : Char) : I0_387.Source.CounterMacros.code c 63 = none := by
  cases compiled : MacroProgram.compile c with
  | none => simp [I0_387.Source.CounterMacros.code,compiled]
  | some pair =>
    obtain ⟨entry,rows⟩ := pair
    have size := I0_387.Source.CounterMacros.compiled_size compiled
    simp only [I0_387.Source.CounterMacros.code,compiled,Option.bind_some]
    exact Array.getElem?_eq_none size

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem Seen.source_letter {nodes : List (Nat × Nat)} {c first last g begin s}
    (here : Seen SourceControl.sourceStep nodes begin first (s : Store V))
    (closed : StepClosed SourceControl.sourceStep physicalStep (fun n => n ∈ nodes))
    (supported : c ∈ alphabet.toList) (desc : glyph c = some g)
    (checked : sourceLetterCheck c first last = true) :
    Seen SourceControl.sourceStep nodes begin last (g.atoms.foldl effect s) := by
  cases compiled : MacroProgram.compile c with
  | none => simp [sourceLetterCheck, compiled] at checked
  | some result =>
    obtain ⟨pc, rows⟩ := result
    have entryAt : start c = some pc := by simp [start, compiled]
    have code : I0_387.Source.CounterMacros.code c = (fun a => rows[a]?) := by
      funext a
      simp [I0_387.Source.CounterMacros.code, compiled]
    obtain ⟨localNodes, localClosed, initial, returned⟩ := return_relation (code_exit c)
      (by simpa only [sourceLetterCheck, compiled, code] using checked)
    have startAt : At (through SourceControl.sourceStep localNodes nodes) begin pc s :=
      at_through.mpr ⟨first,initial,here⟩
    have done := startAt.letter (through_closed localClosed closed)
      (membership_properties supported).1 entryAt desc
    obtain ⟨lastPC,relation,finish⟩ := at_through.mp done
    exact finish.congr (returned lastPC relation)

end I0_387Native.Program
