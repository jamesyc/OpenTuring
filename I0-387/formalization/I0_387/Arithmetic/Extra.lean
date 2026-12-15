module
public import I0_387.Arithmetic.Stack
public import I0_387.Arithmetic.Relocate


@[expose] public section

/-! The exact revised EXTRA block in every arithmetic model. Its 511
operator letters are fixed; all input registers, the stack tail and the
clock of each arithmetic loop are internal model values. -/
namespace I0_387Native.Program
open I0_387.Source I0_387Native.Physical
open I0_387.SourceControl (sourceStep entry template base extraEntry)
open I0_387.Source.CounterMacros (alphabet checks start glyph located template_at membership_properties permitted387)
open SymbolicCodes (modelOps)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
attribute [local irreducible] At AtPhysical fullFrame wordStep List.foldlM snapshot Named.code modelOps word387 revised choice

private theorem word_execution {nodes : List (Nat × Nat)}
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes))
    {word : List Char} {s t : Values V} (run : word.foldlM wordStep s = some t)
    (allowed : ∀ c ∈ word, c ∈ alphabet.toList) (i : Nat)
    (length : i+word.length = 511)
    (spelling : ∀ (j : Nat) (h : j < word.length), word[j] = I0_387.SourceData.newChar (i+j))
    (begin : V) (baseStore : Store V) (bottom : V × V) :
    ∃ x, entry i = some x ∧ (At nodes begin x (snapshot baseStore bottom s) →
      At nodes begin 16 (snapshot baseStore bottom t)) := by
  induction word generalizing i s with
  | nil =>
    rw [List.foldlM_nil] at run
    have same : s = t := Option.some.inj run
    subst t
    simp only [List.length_nil,Nat.add_zero] at length
    subst i
    exact ⟨16,rfl,id⟩
  | cons c word ih =>
    have legal := allowed c (by simp)
    obtain ⟨checked,ascii⟩ := membership_properties legal
    cases step : wordStep s c with
    | none => simp [List.foldlM_cons,step] at run
    | some u =>
      simp only [List.foldlM_cons,step] at run
      obtain ⟨next,cont,tailRun⟩ := ih run (fun d hd => allowed d (by simp [hd])) (i+1)
        (by simp at length; omega)
        (by intro j hj
            have later := spelling (j+1) (by simp [hj])
            change word[j] = I0_387.SourceData.newChar (i+(j+1)) at later
            simpa [Nat.add_assoc,Nat.add_comm 1] using later)
      have digit : c = I0_387.SourceData.newChar i := by
        have head := spelling 0 (by simp)
        change c = I0_387.SourceData.newChar (i+0) at head
        exact head
      have eqTemp := template_at (i := i) (by simp at length; omega) (digit ▸ ascii)
      rw [←digit] at eqTemp
      cases compiled : I0_387.MacroProgram.compile c with
      | none => simp [checks,start,compiled] at checked
      | some compiledCode =>
        obtain ⟨pc,rows⟩ := compiledCode
        have ep : start c = some pc := by simp [start,compiled]
        cases desc : glyph c with
        | none => simp [checks,ep,desc] at checked
        | some g =>
          rw [compiled] at eqTemp
          have small : pc < 63 := by
            obtain ⟨inside,size,_⟩ := I0_387.MacroProgram.compiled_bounds compiled
            exact lt_of_lt_of_le inside size
          have different : pc ≠ 63 := by omega
          have before : i ≠ 511 := by simp at length; omega
          refine ⟨base+64*i+pc,by simp [entry,before,eqTemp],?_⟩
          intro here
          have placed : At nodes begin (located i next pc) (snapshot baseStore bottom s) := by
            have addr : located i next pc = base+64*i+pc := by
              simp [located,I0_387.MacroProgram.exit,different]
            rw [addr]
            exact here
          have done := placed.relocated_letter closed eqTemp compiled cont (by omega) checked ep desc
          rw [word_effect legal desc step baseStore bottom] at done
          exact tailRun done

private theorem drop_head {word rest : List Char} {c : Char} {s mid t : Values V}
    (head : word = c :: rest) (step : wordStep s c = some mid)
    (run : word.foldlM wordStep s = some t) : rest.foldlM wordStep mid = some t := by
  rw [head,List.foldlM_cons,step] at run
  exact run

set_option maxRecDepth 12000 in
theorem At.extra {nodes : List (Nat × Nat)}
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} (baseStore : Store V) (bottom : V × V) (tail : List V)
    (here : At nodes begin extraEntry (snapshot baseStore bottom ⟨0,0,0,tail⟩)) :
    At nodes begin 16 (snapshot baseStore bottom
      ⟨0,0,0,revised.rank.code modelOps :: choice.code modelOps :: tail⟩) := by
  have first : word387 = 'A' :: word387.tail := by unfold word387; rfl
  have firstValue : wordStep (⟨0,0,0,tail⟩ : Values V) 'A' = some ⟨1,0,0,tail⟩ := by
    simp [wordStep]
  have folded := drop_head first firstValue (extra_fold tail)
  obtain ⟨next,nextAt,finish⟩ := word_execution (word := word387.tail)
    (s := ⟨1,0,0,tail⟩)
    (t := ⟨0,0,0,revised.rank.code modelOps :: choice.code modelOps :: tail⟩) closed folded
    (fun c hc => permitted387 c (List.mem_of_mem_tail hc)) 1
    (by rw [←compiled_word387]; simp)
    (by rw [←compiled_word387]; intro j hj; simp [Nat.add_comm 1])
    begin baseStore bottom
  have nextCode : entry 1 = some (base+64) := by decide +kernel
  rw [nextCode] at nextAt
  cases nextAt
  apply finish
  have firstRow : sourceStep extraEntry = some (.inc 4 (base+64)) := by decide +kernel
  have update : OpenTuring.Store.set (snapshot baseStore bottom (⟨0,0,0,tail⟩ : Values V)) 4
      ((snapshot baseStore bottom (⟨0,0,0,tail⟩ : Values V)) 4+1) =
      snapshot baseStore bottom ⟨1,0,0,tail⟩ := by
    simpa only [I0_387.Source.CounterMacros.Glyph.atoms,List.foldl_cons,List.foldl_nil,
      effect,snapshot,zero_add] using
      (labels_bank baseStore (pack bottom tail).1 (pack bottom tail).2 0 0 0).1
  exact update ▸ here.increment closed firstRow

end I0_387Native.Program
