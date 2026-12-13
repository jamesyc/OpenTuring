module
public import OpenTuring.Search.Arithmetic.ProgramRuns
public import OpenTuring.Compiler.Source

open OpenTuring.Arithmetic.InternalTrace (Chain)
@[expose] public section

namespace OpenTuring.Compiler.Source

variable {count : Nat}


open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem coded_decrement_zero {s : (Store M (Fin count))} {r : (Fin count)} (zero : s r = 0) :
    (dec r).Runs (.escape 0) s.code s.code := by
  simpa only [dec,Op.effect,zero,↓reduceIte] using Program.Runs.instruction (.decNZ r) s

theorem coded_decrement_positive {s : (Store M (Fin count))} {r : (Fin count)} (nonzero : s r ≠ 0) :
    (dec r).Runs .normal s.code (s.set r (s r-1)).code := by
  simpa only [dec,Op.effect,nonzero,↓reduceIte] using Program.Runs.instruction (.decNZ r) s

theorem coded_decrementIfPositive_zero {r : (Fin count)} {body : (Program (Fin count))} {s : (Store M (Fin count))} (zero : s r = 0) :
    (decrementIfPositive r body).Runs .normal s.code s.code :=
  Program.Runs.leftExit (coded_decrement_zero zero) rfl

theorem coded_decrementIfPositive_pos_normal {r : (Fin count)} {body : (Program (Fin count))} {s : (Store M (Fin count))} {t : M}
    (positive : s r ≠ 0) (run : body.Runs .normal (s.set r (s r-1)).code t) :
    (decrementIfPositive r body).Runs .normal s.code t :=
  Program.Runs.rightExit (coded_decrement_positive positive) run rfl

theorem coded_increment (r : (Fin count)) (s : (Store M (Fin count))) :
    (inc r).Runs .normal s.code (s.set r (s r+1)).code :=
  Program.Runs.instruction (.inc r) s

theorem coded_continue (n : Nat) (s : (Store M (Fin count))) :
    (continue_ (Reg := Fin count) n).Runs (.repeatAt n) s.code s.code :=
  Program.Runs.instruction (.continue_ n) s

private theorem drain_prefix (r : (Fin count)) (body : (Program (Fin count))) (states : M → (Store M (Fin count))) (steps : M)
    (definition : 𝚺ᴬ₁-Function₁ (fun i => (states i).code))
    (atStep : ∀ i < steps, states i r ≠ 0 ∧
      body.Runs (.repeatAt 0) ((states i).set r (states i r-1)).code (states (i+1)).code)
    {final : M} (rest : (Program.seq (dec r) body).Runs .normal (states steps).code final) :
    (Program.seq (dec r) body).Runs .normal (states 0).code final := by
  let edge := fun a b : M => ∃ middle, (dec r).Runs .normal a middle ∧ body.Runs (.repeatAt 0) middle b
  have instructions : ∀ i < steps, edge (states i).code (states (i+1)).code := by
    intro i before
    obtain ⟨nonzero,loops⟩ := atStep i before
    exact ⟨_,coded_decrement_positive nonzero,loops⟩
  have trace := Chain.ofFunction edge (fun i => (states i).code) definition steps instructions
  obtain ⟨suffixSteps,ending,tail,result⟩ := rest
  exact ⟨steps+suffixSteps,ending,trace.trans tail,result⟩

theorem coded_while_done (r : (Fin count)) (body : (Program (Fin count))) (s : (Store M (Fin count))) (zero : s r = 0) :
    (whileDecrementing r body).Runs .normal s.code s.code :=
  Program.Runs.leftExit (coded_decrement_zero zero) rfl

theorem coded_while_more {r : (Fin count)} {body : (Program (Fin count))} {s mid t : (Store M (Fin count))} (nonzero : s r ≠ 0)
    (first : body.Runs .normal (s.set r (s r-1)).code mid.code)
    (rest : (whileDecrementing r body).Runs .normal mid.code t.code) :
    (whileDecrementing r body).Runs .normal s.code t.code :=
  Program.Runs.reenter (coded_decrement_positive nonzero)
    (Program.Runs.rightExit first (coded_continue 1 mid) rfl) rest

/-- Validate an arbitrary model-finite prefix of a counter loop using
its register invariant. The suffix can exit or continue separately. -/
theorem coded_while_prefix (r : (Fin count)) (body : (Program (Fin count))) (states : M → (Store M (Fin count))) (steps : M)
    (definition : 𝚺ᴬ₁-Function₁ (fun i => (states i).code))
    (atStep : ∀ i < steps, states i r ≠ 0 ∧
      body.Runs .normal ((states i).set r (states i r-1)).code (states (i+1)).code)
    {final : M} (rest : (whileDecrementing r body).Runs .normal (states steps).code final) :
    (whileDecrementing r body).Runs .normal (states 0).code final := by
  apply drain_prefix r (.seq body (continue_ 1)) states steps definition _ rest
  intro i before
  obtain ⟨nonzero,executes⟩ := atStep i before
  exact ⟨nonzero,Program.Runs.rightExit executes (coded_continue 1 _) rfl⟩

theorem coded_while (r : (Fin count)) (body : (Program (Fin count))) (states : M → (Store M (Fin count))) (steps : M)
    (definition : 𝚺ᴬ₁-Function₁ (fun i => (states i).code)) (done : states steps r = 0)
    (atStep : ∀ i < steps, states i r ≠ 0 ∧
      body.Runs .normal ((states i).set r (states i r-1)).code (states (i+1)).code) :
    (whileDecrementing r body).Runs .normal (states 0).code (states steps).code :=
  coded_while_prefix r body states steps definition atStep (coded_while_done r body _ done)

theorem coded_clear (r : (Fin count)) (s : (Store M (Fin count))) :
    (clear r).Runs .normal s.code (s.set r 0).code := by
  let states := fun i : M => s.set r (s r-i)
  have definition : 𝚺ᴬ₁-Function₁ (fun i => (states i).code) := by
    have update := Store.writeCode_definable (M := M) r
    have codeAt (i : M) : (states i).code = Store.writeCode r s.code (s r-i) := by
      simp [states,Store.writeCode]
    simp only [codeAt]
    definability
  have done : states (s r) r = 0 := by simp [states]
  have base : states 0 = s := by simp [states,Store.set_same]
  have finish : states (s r) = s.set r 0 := by simp [states]
  have stopped : (clear r).Runs .normal (states (s r)).code (states (s r)).code :=
    Program.Runs.leftExit (coded_decrement_zero done) rfl
  suffices steps : _ by
    simpa only [base,finish,clear] using drain_prefix r (continue_ 0) states (s r) definition steps stopped
  intro i before
  have remaining : 0 < s r-i := Arithmetic.pos_sub_iff_lt.mpr before
  refine ⟨by simpa only [states,Store.get_set] using remaining.ne',?_⟩
  have next : (states i).set r (states i r-1) = states (i+1) := by
    simp [states,Store.set_set,Arithmetic.sub_sub]
  rw [next]
  exact coded_continue 0 _

def increase (targets : List (Fin count)) (s : (Store M (Fin count))) (amount : M) : (Store M (Fin count)) :=
  fun r => if r ∈ targets then s r + amount else s r

theorem coded_increase (targets : List (Fin count)) (distinct : targets.Nodup) (s : (Store M (Fin count))) :
    (block (targets.map inc)).Runs .normal s.code (increase targets s 1).code := by
  induction targets generalizing s with
  | nil => exact Program.Runs.instruction (.break_ 0) s
  | cons r rest ih =>
    obtain ⟨notUsed,tailDistinct⟩ := List.nodup_cons.mp distinct
    let next := s.set r (s r+1)
    have result : increase (r::rest) s 1 = increase rest next 1 := by
      funext i
      by_cases same : i = r
      · subst i
        simp [increase,notUsed,next]
      · simp [increase,next,same,Store.get_set_other]
    cases rest with
    | nil =>
      rw [result]
      exact coded_increment r s
    | cons q qs =>
      rw [result]
      exact Program.Runs.rightExit (coded_increment r s) (ih tailDistinct next) rfl

/-- Transfer a unary counter to any fixed list of distinct destinations.
The same invariant supplies both the move and the two-output copy loop. -/
theorem coded_transfer (source : (Fin count)) (targets : List (Fin count))
    (different : source ∉ targets) (distinct : targets.Nodup) (s : (Store M (Fin count))) :
    (whileDecrementing source (block (targets.map inc))).Runs .normal s.code
      ((increase targets s (s source)).set source 0).code := by
  let states := fun i : M => (increase targets s i).set source (s source-i)
  have definition : 𝚺ᴬ₁-Function₁ (fun i => (states i).code) := by
    apply matrixToVec_definable₁
    intro r
    by_cases same : r = source
    · simp only [Store.set,same,↓reduceIte]
      definability
    · by_cases member : r ∈ targets
      · simp only [Store.set,increase,same,member,↓reduceIte]
        definability
      · simp only [Store.set,increase,same,member,↓reduceIte]
        definability
  have done : states (s source) source = 0 := by simp [states]
  have base : states 0 = s := by
    funext r
    by_cases same : r = source <;> simp [states,increase,same]
  have finish : states (s source) = (increase targets s (s source)).set source 0 :=
    by simp [states]
  have trace := coded_while source (block (targets.map inc)) states (s source) definition done
  suffices steps : _ by
    simpa only [base,finish] using trace steps
  intro i before
  have available : 0 < s source-i := Arithmetic.pos_sub_iff_lt.mpr before
  let next := (states i).set source (states i source-1)
  have result : increase targets next 1 = states (i+1) := by
    funext r
    by_cases same : r = source
    · subst r
      simp [next,states,increase,different,Arithmetic.sub_sub]
    · simp only [states,next,increase,Store.set,same,↓reduceIte]
      by_cases member : r ∈ targets <;> simp [member,add_assoc]
  exact ⟨by simpa only [states,Store.get_set] using available.ne',
    by simpa only [result] using coded_increase targets distinct next⟩

theorem coded_move {a b : (Fin count)} (different : a ≠ b) (s : (Store M (Fin count))) :
    (move a b).Runs .normal s.code ((s.set a 0).set b (s b+s a)).code := by
  have final : (increase [b] s (s a)).set a 0 = (s.set a 0).set b (s b+s a) := by
    funext r
    by_cases ra : r = a <;> by_cases rb : r = b <;> simp_all [increase,Store.set]
  simpa [move,block,final,different] using coded_transfer a [b] (by simpa using different) (by simp) s

theorem coded_copy_with {a b scratch : (Fin count)} (ab : a ≠ b) (au : a ≠ scratch) (bu : b ≠ scratch) (s : (Store M (Fin count)))
    (zeroScratch : s scratch = 0) :
    (Program.seq (whileDecrementing a (.seq (inc b) (inc scratch))) (move scratch a)).Runs .normal s.code (s.set b (s b+s a)).code := by
  let stage := (increase [b,scratch] s (s a)).set a 0
  have spread : (whileDecrementing a (.seq (inc b) (inc scratch))).Runs .normal s.code stage.code :=
    coded_transfer a [b,scratch] (by simp [ab,au]) (by simp [bu]) s
  have restore := coded_move (Ne.symm au) stage
  have final : (stage.set scratch 0).set a (stage a+stage scratch) = s.set b (s b+s a) := by
    funext r
    by_cases ra : r = a <;> by_cases rb : r = b <;> by_cases ru : r = scratch <;>
      simp_all [stage,increase,Store.set,Ne.symm ab,Ne.symm au,Ne.symm bu]
  rw [final] at restore
  exact Program.Runs.rightExit spread restore rfl
/-- Full arithmetic supplies induction for loops whose interior
counter can grow, provided a definable measure strictly decreases. -/
theorem coded_while_measure [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (r : (Fin count)) (body : (Program (Fin count))) (measure : M → M)
    (measureDef : 𝚺ᴬ₁-Function₁ measure) (I : M → Prop) (invariantDef : 𝚺ᴬ₁-Predicate I)
    (advance : ∀ state : M, I state → Store.ofCode state r ≠ 0 →
      ∃ next : M, body.Runs .normal
        (Store.writeCode r state (Store.ofCode state r-1)) next ∧
        I next ∧ measure next < measure state) :
    ∀ start : M, I start → ∃ finish : M,
      (whileDecrementing r body).Runs .normal start finish ∧ I finish ∧ Store.ofCode finish r = 0 := by
  let result := fun start : M => ∃ finish : M,
    (whileDecrementing r body).Runs .normal start finish ∧ I finish ∧ Store.ofCode finish r = 0
  have runs := (whileDecrementing r body).runs_definable (M := M) .normal
  have read := Store.read_definable (M := M) r
  have resultDef : 𝚺ᴬ₁-Predicate result := by unfold result; definability
  let P := fun m : M => ∀ state : M, measure state ≤ m → I state → result state
  have invariantSigma : 𝚺ᴬ_[2]-Predicate I := .of_lt invariantDef (by decide)
  have resultPi : 𝚷ᴬ_[2]-Predicate result := .of_lt resultDef (by decide)
  have measureBound : 𝚺ᴬ₁-Relation (fun state m => measure state ≤ m) := by definability
  have boundSigma : 𝚺ᴬ_[2]-Relation (fun state m => measure state ≤ m) := .of_lt measureBound (by decide)
  have pred : 𝚷ᴬ_[2]-Predicate P := by
    change 𝚷ᴬ_[2].Definable (fun v : Fin 1 → M => ∀ state : M, measure state ≤ v 0 → I state → result state)
    apply Bounding.HierarchySymbol.Definable.all
    exact Bounding.HierarchySymbol.Definable.imp boundSigma
      (Bounding.HierarchySymbol.Definable.imp (invariantSigma.retraction (fun _ => 0))
        (resultPi.retraction (fun _ => 0)))
  have complete : ∀ n : M, P n := by
    apply InductionOnHierarchy.order_induction_sigma 𝚷 2 pred
    intro bound smaller state admissible invariant
    by_cases stop : Store.ofCode state r = 0
    · have exit : (dec r).Runs (.escape 0) state state := Or.inl ⟨rfl,stop,rfl⟩
      exact ⟨state,Program.Runs.leftExit exit rfl,invariant,stop⟩
    · obtain ⟨next,run,nextInvariant,decreases⟩ := advance state invariant stop
      obtain ⟨endState,tail,done,zero⟩ :=
        smaller (measure next) (lt_of_lt_of_le decreases admissible) next le_rfl nextInvariant
      have consume : (dec r).Runs .normal state (Store.writeCode r state (Store.ofCode state r-1)) :=
        Or.inr ⟨rfl,stop,rfl⟩
      have again : (continue_ (Reg := Fin count) 1).Runs (.repeatAt 1) next next := ⟨rfl,rfl⟩
      have loop := Program.Runs.rightExit run again (out := .repeatAt 0) rfl
      exact ⟨endState,Program.Runs.reenter consume loop tail,done,zero⟩
  intro start invariant
  exact complete (measure start) start le_rfl invariant

end OpenTuring.Compiler.Source
