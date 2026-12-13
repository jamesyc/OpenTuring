module
public import I0_387.Arithmetic.Control

/-! An internally terminating tape trace bounds every register subsequently
observed at a checked source boundary. This supplies the numerical
contradiction used by a proof-search scheduler with unbounded candidates. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset I0_387.Physical
open I0_387Native.Physical I0_387Native.Unary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem finite_trace_bound {format : OpenTuring.Machine.Packed.RowFormat} (table : Table format) (last : V) :
    ∃ bound : V, ∀ t ≤ last, trace table t (0 : V) ≤ bound := by
  induction last using ISigma1.sigma1_succ_induction with
  | zero =>
    refine ⟨trace table (0 : V) 0,fun t ht => ?_⟩
    have eq : t = 0 := le_antisymm ht (by simp)
    rw [eq]
  | succ n ih =>
    obtain ⟨bound,known⟩ := ih
    refine ⟨max bound (trace table (n+1) (0 : V)),fun t ht => ?_⟩
    rcases lt_or_eq_of_le ht with h | rfl
    · exact (known t (lt_succ_iff_le.mp h)).trans (le_max_left _ _)
    · exact le_max_right _ _
  | hP => definability

theorem halted_trace_bound (halt : (haltsDef I0_387.offsetMachine).val.Evalb (![] : Fin 0 → V)) :
    ∃ bound : V, ∀ t : V, trace I0_387.offsetMachine t (0 : V) ≤ bound := by
  obtain ⟨last,stopped⟩ := (haltsDef_eval I0_387.offsetMachine).mp halt
  have terminal : Terminal I0_387.offsetMachine (trace I0_387.offsetMachine last (0 : V)) := by
    rw [trace_from_blank]
    exact stopped
  obtain ⟨bound,known⟩ := finite_trace_bound I0_387.offsetMachine last
  refine ⟨bound,fun t => ?_⟩
  rcases le_total t last with before | after
  · exact known t before
  · obtain ⟨delay,rfl⟩ := exists_add_of_le after
    rw [trace_add,trace_terminal terminal]
    exact known last (le_refl _)

private theorem push_retains (b : Bool) (x : V) : x ≤ modelPush b x := by
  rw [modelPush,two_mul]
  exact (show x ≤ x+x by simp).trans (by simp)

private theorem repeat_retains (n tail : V) : tail ≤ ones n tail := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => simp
  | succ n ih => rw [ones_succ]; exact ih.trans (push_retains _ _)
  | hP => unfold ones; definability

private theorem repeat_counts (n tail : V) : n ≤ ones n tail := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => simp
  | succ n ih =>
    rw [ones_succ,o,modelPush,two_mul]
    simp only [Bool.toNat_true,Nat.cast_one]
    have extend : ones n tail ≤ ones n tail+ones n tail := by simp
    simpa only [add_comm (1 : V)] using add_le_add_right (ih.trans extend) (1 : V)
  | hP => unfold ones; definability

private theorem pack_retains (word : List Bool) (tail : V) : tail ≤ word.foldr modelPush tail := by
  induction word with
  | nil => exact le_refl _
  | cons b rest ih => exact ih.trans (push_retains b _)

private theorem file_bounds {value : V} {bank : List V} (inside : value ∈ bank) :
    value ≤ file bank 0 := by
  induction bank with
  | nil => exact (List.not_mem_nil inside).elim
  | cons first rest ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact (le_of_lt (lt_add_one _)).trans (repeat_counts _ _)
    · exact (ih later).trans ((push_retains false _).trans (repeat_retains _ _))

theorem frame_bounds {bank : List V} {x : V} (present : x ∈ bank) (a : Nat) (gap left : V) :
    x ≤ fullFrame a gap left bank := by
  have bounds := (file_bounds present).trans ((push_retains false _).trans
    ((push_retains false _).trans ((repeat_retains gap _).trans (pack_retains (boundary a).right _))))
  have projection : π₂ (π₂ (fullFrame a gap left bank)) =
      (boundary a).right.foldr modelPush (rightWord gap bank) := by
    simp [fullFrame,modelWindow,modelConfig]
  exact (projection.symm ▸ bounds).trans
    ((pi₂_le_self (π₂ (fullFrame a gap left bank))).trans (pi₂_le_self _))

theorem At.register_bound {nodes : List (Nat × Nat)} {a : Nat} {s : Store V} {bound : V}
    (here : At nodes (0 : V) a s) (bounded : ∀ t, trace I0_387.offsetMachine t (0 : V) ≤ bound)
    {i : Nat} (active : i ∈ logicalSlot) : s i ≤ bound := by
  obtain ⟨b,_,gap,left,time,run⟩ := here
  have present : s i ∈ layout s := List.mem_map.mpr ⟨i,active,rfl⟩
  exact ((frame_bounds present b gap left).trans_eq run.symm).trans (bounded time)

end I0_387Native.Program
