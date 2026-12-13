module

public import OpenTuring.Arithmetic.SchedulerMeasure
public import OpenTuring.Search.PendingInput

open OpenTuring.Arithmetic.InternalTrace (Chain)

/-! Fair search over internally finite trial chains in a model of PA. -/

@[expose] public section

namespace OpenTuring.Search.ModelScheduler

open OpenTuring.Compiler.Source (schedulerBudget schedulerBudget_definable schedulerBudget_tail schedulerBudget_next definableAllCons)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def trialIncumbent (seed pending incumbent : M) : M := if pending = 0 then seed else incumbent

/-- A round either halts or carries a bounded residual into the next round. -/
def Total (code : M → M → M → M → M) (normal halt : M → M → Prop) : Prop :=
  ∀ n p g t : M, (∃ final, halt (code n p g t) final) ∨
    ∃ q ≤ pendingInput n p, ∃ nextWord scratch, normal (code n p g t)
      (code (nextIndex n p) q nextWord scratch)

/-- A valid encoded trial checks its incumbent and either reaches the
specified goal or continues with its proposal and residual. -/
def Exact (code : M → M → M → M → M) (normal halt : M → M → Prop)
    (seed goal : M) (inputMatches : M → M → M → M → Prop) : Prop :=
  ∀ n p g t : M, ∀ {input old proposal residual : M},
    inputMatches input old proposal residual → pendingInput n p = input →
    trialIncumbent seed p g = old → ∃ scratch,
      if proposal = goal then halt (code n p g t) scratch
      else normal (code n p g t) (code (nextIndex n p) residual proposal scratch)

/-- Each valid edge has an input encoding for every chosen continuation. -/
def Encodes (wordCode : M → M) (trial : M → M → Prop)
    (inputMatches : M → M → M → M → Prop) : Prop :=
  ∀ {x y : M}, trial x y → ∀ tail, ∃ input, inputMatches input (wordCode x) (wordCode y) tail

variable {code : M → M → M → M → M} {normal halt trial : M → M → Prop}
  {wordCode : M → M} {seed goal : M} {inputMatches : M → M → M → M → Prop}

def Terminates (normal halt : M → M → Prop) (s : M) : Prop :=
  ∃ n last final : M, Chain normal n s last ∧ halt last final

theorem Terminates.of_halt {s t : M} (stopped : halt s t) :
    Terminates normal halt s :=
  ⟨0,s,t,Chain.refl _ _,stopped⟩

theorem Terminates.prepend {s t : M} (first : normal s t)
    (stops : Terminates normal halt t) : Terminates normal halt s := by
  obtain ⟨n,last,final,trace,done⟩ := stops
  exact ⟨1+n,last,final,(Chain.single first).trans trace,done⟩

theorem terminates_definable (normalDef : 𝚺ᴬ₁-Relation normal) (haltDef : 𝚺ᴬ₁-Relation halt) : 𝚺ᴬ₁-Predicate (Terminates normal halt) := by
  change 𝚺ᴬ₁.Definable (fun v : Fin 1 → M => Terminates normal halt (v 0))
  simp only [Terminates,Chain]
  definability

set_option maxHeartbeats 1500000 in
/-- Every positive pending word is eventually tried with a reset
current word, unless a trial has already halted. -/
theorem seek (codeDef : 𝚺ᴬ₁-Function₄ code)
    (normalDef : 𝚺ᴬ₁-Relation normal) (haltDef : 𝚺ᴬ₁-Relation halt)
    (total : Total code normal halt) (target : M)
    (success : ∀ current scratchWord, Terminates normal halt (code target 0 current scratchWord)) :
    ∀ n p g t : M, n ≤ target → p ≤ target → Terminates normal halt (code n p g t) := by
  let P := fun budget : M => ∀ n p g t : M, n ≤ target → p ≤ target →
    schedulerBudget target n p = budget → Terminates normal halt (code n p g t)
  letI coding : 𝚺ᴬ_[2]-Function₄ code :=
    codeDef.of_lt (by decide)
  have terminates : 𝚷ᴬ_[2]-Predicate (Terminates normal halt) :=
    (terminates_definable normalDef haltDef).of_lt (by decide)
  have compare : 𝚺ᴬ_[2]-Function₂ (schedulerBudget target) :=
    (schedulerBudget_definable target).of_lt (by decide)
  have aCode : 𝚷ᴬ_[2]-Predicate P := by
    have idx : 𝚺ᴬ_[2].Definable (fun v : Fin 5 → M => v 3 ≤ target) := by definability
    have pending : 𝚺ᴬ_[2].Definable (fun v : Fin 5 → M => v 2 ≤ target) := by definability
    have comparison : 𝚺ᴬ_[2].Definable (fun v : Fin 3 → M => v 0 = schedulerBudget target (v 1) (v 2)) := compare
    have budget : 𝚺ᴬ_[2].Definable (fun v : Fin 5 → M => schedulerBudget target (v 3) (v 2) = v 4) :=
      (comparison.retraction (![4,3,2] : Fin 3 → Fin 5)).of_iff (fun _ => eq_comm)
    have run : 𝚷ᴬ_[2].Definable (fun v : Fin 5 → M => Terminates normal halt (code (v 3) (v 2) (v 1) (v 0))) := by
      exact terminates.comp (Bounding.HierarchySymbol.DefinableFunction₄.comp
        (F := code) (.var 3) (.var 2) (.var 1) (.var 0))
    have typed := idx.imp (Γ := 𝚷) (pending.imp (Γ := 𝚷) (budget.imp (Γ := 𝚷) run))
    exact definableAllCons (definableAllCons (definableAllCons (definableAllCons typed)))
  have all := InductionOnHierarchy.order_induction_sigma 𝚷 2 aCode (fun budget ih => by
    intro n p g t indexBound pendingBound equals
    by_cases empty : p=0
    · subst p
      rcases lt_or_eq_of_le indexBound with before | rfl
      · rcases total n 0 g t with stopped | ⟨q,limit,c,u,run⟩
        · exact Terminates.of_halt stopped.choose_spec
        · have nextBound : q ≤ n := by simpa [pendingInput] using limit
          have new := schedulerBudget_next target n q before (nextBound.trans indexBound)
          have decreasing : schedulerBudget target (n+1) q < budget := new.trans_eq equals
          have stops := ih _ decreasing (n+1) q c u (succ_le_iff_lt.mpr before)
            (nextBound.trans indexBound) rfl
          have normalized : normal (code n 0 g t) (code (n+1) q c u) := by
            simpa [nextIndex] using run
          exact stops.prepend normalized
      · exact success g t
    · rcases total n p g t with stopped | ⟨q,limit,c,u,run⟩
      · exact Terminates.of_halt stopped.choose_spec
      · have nextBound : q ≤ p-1 := by simpa [pendingInput,empty] using limit
        have earlier : p-1 < p := by
          rcases zero_or_succ p with z | ⟨k,eq⟩
          · exact (empty z).elim
          · rw [eq,Arithmetic.add_sub_self]
            exact lt_add_one _
        have decreasing := (schedulerBudget_tail target n (nextBound.trans_lt earlier)).trans_eq equals
        have stops := ih _ decreasing n q c u indexBound ((le_of_lt (nextBound.trans_lt earlier)).trans pendingBound) rfl
        have normalized : normal (code n p g t) (code n q c u) := by
          simpa [nextIndex,empty] using run
        exact stops.prepend normalized)
  intro n p g t index pending
  exact all (schedulerBudget target n p) n p g t index pending rfl

/-- A stream starts at a reset or a paid pending word. Scratch belongs
to the machine state and ranges over all possible previous trials. -/
def WorksAt (code : M → M → M → M → M) (normal halt : M → M → Prop) (seed word input : M) : Prop :=
  (∀ i t : M, Terminates normal halt (code i (input+1) word t)) ∧
    (word = seed → ∀ g t : M, Terminates normal halt (code input 0 g t))

def HasInput (code : M → M → M → M → M) (normal halt : M → M → Prop) (seed word : M) : Prop :=
  ∃ input, WorksAt code normal halt seed word input

theorem worksAt_definable (codeDef : 𝚺ᴬ₁-Function₄ code)
    (normalDef : 𝚺ᴬ₁-Relation normal) (haltDef : 𝚺ᴬ₁-Relation halt) : 𝚷ᴬ_[2]-Relation (WorksAt code normal halt seed) := by
  letI coding : 𝚺ᴬ_[2]-Function₄ code :=
    codeDef.of_lt (by decide)
  have terminates : 𝚷ᴬ_[2]-Predicate (Terminates normal halt) :=
    (terminates_definable normalDef haltDef).of_lt (by decide)
  have pending : 𝚷ᴬ_[2].Definable (fun v : Fin 4 → M =>
      Terminates normal halt (code (v 1) (v 3+1) (v 2) (v 0))) := by
    refine terminates.comp (Bounding.HierarchySymbol.DefinableFunction₄.comp
      (F := code) (.var 1) ?_ (.var 2) (.var 0))
    definability
  have reset : 𝚷ᴬ_[2].Definable (fun v : Fin 4 → M =>
      Terminates normal halt (code (v 3) 0 (v 1) (v 0))) :=
    terminates.comp (Bounding.HierarchySymbol.DefinableFunction₄.comp (F := code)
      (.var 3) (.const 0) (.var 1) (.var 0))
  have literal : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => v 0 = seed) := by definability
  exact (definableAllCons (definableAllCons pending)).and
    (literal.imp (Γ := 𝚷) (definableAllCons (definableAllCons reset)))

theorem hasInput_definable (codeDef : 𝚺ᴬ₁-Function₄ code)
    (normalDef : 𝚺ᴬ₁-Relation normal) (haltDef : 𝚺ᴬ₁-Relation halt) : 𝚺ᴬ_[3]-Predicate (HasInput code normal halt seed) := by
  have works : 𝚺ᴬ_[3]-Relation (WorksAt code normal halt seed) :=
    (worksAt_definable (seed := seed) codeDef normalDef haltDef).of_lt (by decide)
  unfold HasInput
  definability

theorem trial_hasInput (exactTrial : Exact code normal halt seed goal inputMatches)
    (encode : Encodes wordCode trial inputMatches) {x y : M} (step : trial x y)
    (downstream : wordCode y = goal ∨ HasInput code normal halt seed (wordCode y)) :
    HasInput code normal halt seed (wordCode x) := by
  have suitable :
      ∃ tail : M, wordCode y ≠ goal → ∀ i t, Terminates normal halt (code i tail (wordCode y) t) := by
    rcases downstream with endNow | ⟨next,replay⟩
    · exact ⟨0,fun nonfinal => (nonfinal endNow).elim⟩
    · exact ⟨next+1,fun _ => replay.1⟩
  obtain ⟨tail,carry⟩ := suitable
  obtain ⟨input,matched⟩ := encode step tail
  have use (n p g t : M) (ready : pendingInput n p = input)
      (value : trialIncumbent seed p g = wordCode x) : Terminates normal halt (code n p g t) := by
    obtain ⟨scratchWord,run⟩ := exactTrial n p g t matched ready value
    by_cases endNow : wordCode y = goal
    · exact .of_halt (by simpa only [endNow,ite_true] using run)
    · exact (carry endNow (nextIndex n p) scratchWord).prepend
        (by simpa only [endNow,ite_false] using run)
  refine ⟨input,?_,?_⟩
  · intro index scratchWord
    have nonzero : input+1≠0 := (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one input)).ne'
    exact use index (input+1) (wordCode x) scratchWord
      (by simp [pendingInput,nonzero]) (by simp [trialIncumbent,nonzero])
  · intro isStart current scratchWord
    exact use input 0 current scratchWord
      (by simp [pendingInput]) (by simp [trialIncumbent,isStart])

set_option maxHeartbeats 1500000 in
theorem chain_hasInput (codeDef : 𝚺ᴬ₁-Function₄ code)
    (normalDef : 𝚺ᴬ₁-Relation normal) (haltDef : 𝚺ᴬ₁-Relation halt)
    (wordDef : 𝚺ᴬ₁-Function₁ wordCode) (exactTrial : Exact code normal halt seed goal inputMatches)
    (encode : Encodes wordCode trial inputMatches) {n x y : M} (chain : Chain trial n x y) (positive : 0 < n)
    (target : wordCode y = goal) : HasInput code normal halt seed (wordCode x) := by
  obtain ⟨trace,_,first,last,steps⟩ := chain
  let P := fun k : M => k < n → HasInput code normal halt seed (wordCode trace.[n-1-k])
  have existsTrial := hasInput_definable (seed := seed) codeDef normalDef haltDef
  letI : 𝚺ᴬ₁-Function₁ wordCode := wordDef
  have traceDef : 𝚺ᴬ₁-Function₁ (fun k : M => trace.[n-1-k]) := by definability
  have word : 𝚺ᴬ₁-Function₁ (fun k : M => wordCode trace.[n-1-k]) :=
    Bounding.HierarchySymbol.DefinableFunction₁.comp (F := wordCode) traceDef
  have arg : 𝚺ᴬ_[3].DefinableFunction (fun v : Fin 1 → M => wordCode trace.[n-1-v 0]) :=
    word.of_lt (by decide)
  have before : 𝚷ᴬ_[3]-Predicate (fun k : M => k<n) := by definability
  have definition : 𝚺ᴬ_[3]-Predicate P := before.imp (Γ := 𝚺) (existsTrial.comp arg)
  have adjacent {k : M} (bound : k+1 < n) : n-1-(k+1)+1=n-1-k := by
    rw [← Arithmetic.sub_sub]
    have enough : 1 ≤ n-1-k := by
      apply pos_iff_one_le.mp
      apply Arithmetic.pos_sub_iff_lt.mpr
      rw [← tsub_add_cancel_of_le (pos_iff_one_le.mp positive)] at bound
      exact (add_lt_add_iff_right 1).mp bound
    exact tsub_add_cancel_of_le enough
  have ends : n-1+1=n := tsub_add_cancel_of_le (pos_iff_one_le.mp positive)
  have previous : n-1<n := by
    have before := lt_add_one (n-1)
    rwa [ends] at before
  have back {source destination : M} (edge : trial source destination)
      (next : wordCode destination = goal ∨ HasInput code normal halt seed (wordCode destination)) :
      HasInput code normal halt seed (wordCode source) :=
    trial_hasInput (trial := trial) (wordCode := wordCode) exactTrial encode edge next
  have all := InductionOnHierarchy.succ_induction_sigma 𝚺 3 definition (by
    intro _
    simp only [Arithmetic.sub_zero]
    refine back (steps _ previous) ?_
    exact Or.inl (by rw [ends,last,target])) (fun k ih fit => by
      have before : k < n := (lt_add_one k).trans fit
      have less : n-1-(k+1) < n := by
        exact lt_of_le_of_lt (Arithmetic.sub_le_self ..) previous
      refine back (steps _ less) ?_
      exact Or.inr (by rw [adjacent fit]; exact ih before))
  have atFirst := all (n-1) previous
  simpa only [P,Arithmetic.sub_self,first] using atFirst

/-- An internal finite trial chain between distinct encoded endpoints forces
the scheduler to halt from its all-zero state. The chain length and witnesses
remain inside the arithmetic model. -/
theorem terminates_of_trial_chain (codeDef : 𝚺ᴬ₁-Function₄ code)
    (normalDef : 𝚺ᴬ₁-Relation normal) (haltDef : 𝚺ᴬ₁-Relation halt)
    (wordDef : 𝚺ᴬ₁-Function₁ wordCode) (total : Total code normal halt)
    (exactTrial : Exact code normal halt seed goal inputMatches)
    (encode : Encodes wordCode trial inputMatches) (different : seed ≠ goal) {a b n : M}
    (start : wordCode a = seed) (last : wordCode b = goal) (chain : Chain trial n a b) :
    Terminates normal halt (code 0 0 0 0) := by
  have positive : 0 < n := by
    by_contra notpos
    have zero : n = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt notpos)
    obtain ⟨trace,_,begins,ends,_⟩ := chain
    rw [zero] at ends
    exact different (start.symm.trans ((congrArg wordCode (begins.symm.trans ends)).trans last))
  obtain ⟨target,ready⟩ := chain_hasInput codeDef normalDef haltDef wordDef exactTrial encode chain positive last
  exact seek codeDef normalDef haltDef total target (ready.2 start) 0 0 0 0
    (Arithmetic.zero_le _) (Arithmetic.zero_le _)

end OpenTuring.Search.ModelScheduler
