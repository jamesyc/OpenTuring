module
public import I0_387.Arithmetic.Runtime

/-! Internally finite register loops are interpreted by the literal tape
trace. A finite control relation is a finite disjunction of arithmetic
predicates, so it does not restrict a model clock to standard naturals. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset I0_387.Physical
open I0_387Native.Physical I0_387Native.Unary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem pack_defined {k : Nat} (word : List Bool) (tail : (Fin k → V) → V)
    (defined : 𝚺ᴬ₁.DefinableFunction tail) :
    𝚺ᴬ₁.DefinableFunction (fun n => word.foldr modelPush (tail n)) := by
  induction word with
  | nil => exact defined
  | cons b rest ih =>
    simp only [List.foldr_cons,modelPush]
    definability

private theorem file_defined {k : Nat} (fields : List ((Fin k → V) → V))
    (defined : ∀ f ∈ fields, 𝚺ᴬ₁.DefinableFunction f) :
    𝚺ᴬ₁.DefinableFunction (fun n => file (fields.map (fun f => f n)) (0 : V)) := by
  induction fields with
  | nil => simp only [List.map_nil,file,List.foldr_nil]; definability
  | cons f rest ih =>
    have head := defined f (by simp)
    have tail := ih (fun g hg => defined g (List.mem_cons_of_mem f hg))
    simp only [List.map_cons,file,List.foldr_cons,block,ones,z,modelPush]
    definability

theorem frame_defined {k : Nat} (a : Nat) (gap left : (Fin k → V) → V)
    (fields : List ((Fin k → V) → V))
    (gapD : 𝚺ᴬ₁.DefinableFunction gap) (leftD : 𝚺ᴬ₁.DefinableFunction left)
    (fieldsD : ∀ f ∈ fields, 𝚺ᴬ₁.DefinableFunction f) :
    𝚺ᴬ₁.DefinableFunction (fun n => fullFrame a (gap n) (left n) (fields.map (fun f => f n))) := by
  have bank := file_defined fields fieldsD
  have rightD : 𝚺ᴬ₁.DefinableFunction
      (fun n => rightWord (gap n) (fields.map (fun f => f n))) := by
    unfold rightWord ones z modelPush
    definability
  have leftPack := pack_defined (boundary a).left left leftD
  have rightPack := pack_defined (boundary a).right _ rightD
  unfold fullFrame modelWindow modelConfig
  definability

def AtPhysical (start : V) (a : Nat) (s : Store V) : Prop :=
  ∃ gap left, ModelReaches I0_387.offsetMachine start (fullFrame a gap left (layout s))

attribute [local irreducible] fullFrame trace I0_387.offsetMachine

theorem atPhysical_defined (start : V) (a : Nat) (regs : V → Store V)
    (graphs : ∀ i, 𝚺ᴬ₁-Function₁[V] (fun n => regs n i)) :
    𝚺ᴬ₁-Predicate[V] (fun n => AtPhysical start a (regs n)) := by
  let fields := logicalSlot.map (fun i => fun v : Fin 3 → V => regs (v 2) i)
  have fieldD (f : (Fin 3 → V) → V) (hf : f ∈ fields) : 𝚺ᴬ₁.DefinableFunction f := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    let _ := graphs i
    have projection : 𝚺ᴬ₁.DefinableFunction (V := V) (fun v : Fin 3 → V => v 2) := by definability
    exact Bounding.HierarchySymbol.DefinableFunction₁.comp (F := fun n => regs n i) projection
  have frame : 𝚺ᴬ₁.DefinableFunction
      (fun v : Fin 3 → V => fullFrame a (v 0) (v 1) (layout (regs (v 2)))) := by
    simpa only [fields,layout,List.map_map,Function.comp_def] using
      frame_defined a (fun v : Fin 3 → V => v 0) (fun v : Fin 3 → V => v 1) fields
        (by definability) (by definability) fieldD
  let frameAt (v : Fin 4 → V) := fullFrame a (v 1) (v 2) (layout (regs (v 3)))
  let traceAt (v : Fin 4 → V) := trace I0_387.offsetMachine (v 0) start
  have frameD : 𝚺ᴬ₁.DefinableFunction frameAt := by
    simpa [frameAt] using frame.retraction (![1,2,3] : Fin 3 → Fin 4)
  have traced : 𝚺ᴬ₁-Function₂[V] (trace I0_387.offsetMachine) := (trace_defined I0_387.offsetMachine).to_definable
  have traceD : 𝚺ᴬ₁.DefinableFunction traceAt := by
    simpa [traceAt,Matrix.comp_vecCons',Function.comp_def] using
      traced.retractiont (![ #0, &start] : Fin 2 → ArithmeticSemiterm V 4)
  have equality : 𝚺ᴬ₁.Definable (V := V) (fun v : Fin 2 → V => v 0 = v 1) := by definability
  have each : ∀ i, 𝚺ᴬ₁.DefinableFunction ((![traceAt,frameAt] : Fin 2 → (Fin 4 → V) → V) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact traceD
    | succ i =>
      have h : i = 0 := Subsingleton.elim _ _
      subst i
      exact frameD
  have eqD : 𝚺ᴬ₁.Definable (fun v => traceAt v = frameAt v) := by
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using equality.substitution each
  apply eqD.exsCons.exsCons.exsCons.of_iff
  intro v
  simp only [AtPhysical,ModelReaches,traceAt,frameAt,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  exact ⟨fun ⟨gap,left,time,h⟩ => ⟨left,gap,time,h⟩,
    fun ⟨gap,left,time,h⟩ => ⟨left,gap,time,h⟩⟩

def At (nodes : List (Nat × Nat)) (start : V) (a : Nat) (s : Store V) : Prop :=
  ∃ b, (a,b) ∈ nodes ∧ AtPhysical start b s

theorem at_defined (nodes : List (Nat × Nat)) (start : V) (a : Nat) (regs : V → Store V)
    (graphs : ∀ i, 𝚺ᴬ₁-Function₁[V] (fun n => regs n i)) :
    𝚺ᴬ₁-Predicate[V] (fun n => At nodes start a (regs n)) := by
  induction nodes with
  | nil =>
    have d : 𝚺ᴬ₁-Predicate[V] (fun _ => False) := by definability
    exact d.of_iff (by simp [At])
  | cons pair rest ih =>
    obtain ⟨c,b⟩ := pair
    by_cases eq : a = c
    · subst c
      have one := atPhysical_defined start b regs graphs
      apply (one.or ih).of_iff
      intro n
      simp only [At,List.mem_cons,Prod.mk.injEq]
      aesop
    · apply ih.of_iff
      intro n
      simp [At,List.mem_cons,Prod.mk.injEq,eq]

theorem At.repeat_at {nodes : List (Nat × Nat)} {start limit : V} {a : Nat}
    (regs : V → Store V) (graphs : ∀ i, 𝚺ᴬ₁-Function₁[V] (fun n => regs n i))
    (initial : At nodes start a (regs 0))
    (step : ∀ i < limit, At nodes start a (regs i) → At nodes start a (regs (i+1))) :
    ∀ n ≤ limit, At nodes start a (regs n) := by
  intro n
  induction n using ISigma1.sigma1_succ_induction with
  | zero => exact fun _ => initial
  | succ i ih =>
    intro fit
    have before := succ_le_iff_lt.mp fit
    exact step i before (ih (le_of_lt before))
  | hP =>
    have defined := at_defined nodes start a regs graphs
    definability

end I0_387Native.Program
