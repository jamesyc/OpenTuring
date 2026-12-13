module
public import OpenTuring.Arithmetic.OmegaZFC
public import I3_276.Machine.ArithmeticRows
public import I3_276.Proof.HaltingFormula
public import OpenTuring.Arithmetic.DefinableClasses
public import OpenTuring.Theory.I3.ArithmeticSentences
public import OpenTuring.Arithmetic.StandardRun
public import OpenTuring.Theory.I3.ArithmeticSoundness

open OpenTuring.Logic.Membership
@[expose] public section
open OpenTuring.Arithmetic.Syntax

open OpenTuring.Theory.I3

open I3_276.Shared

open OpenTuring

namespace I3_276.Clock
open OpenTuring.Arithmetic.Machine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Decode the clock result at one internal arithmetic index. -/
def clockCoordinates : ArithmeticSemisentence 4 :=
  “i q l r. ∃ code, !((clockBlueprint machine).resultDef) code i 0 ∧ !pair₃Def code q l r”

theorem clockCoordinates_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (i q l r : M) :
    clockCoordinates.Evalb ![i,q,l,r] ↔ clock machine i (0 : M) = encode q l r := by
  simp [clockCoordinates,clock_eval,pair₃_defined.iff,encode,Semiformula.eval_rew,Function.comp_def,
    Matrix.comp_vecCons',Empty.eq_elim,Matrix.empty_eq,Matrix.constant_eq_singleton]

end I3_276.Clock

namespace I3_276.Clock

open OpenTuring.Machine.Packed hiding Configuration
open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.SetTheory.Arithmetic (At FunctionOn Succ)
open OpenTuring.Logic.FirstOrder.Internal (ConfigurationCode)
open OpenTuring.Logic.FirstOrder.Expanded.OmegaDomain
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.SquareRepresentation OpenTuring.Arithmetic.Machine

variable {V : Type} {E G : V → V → Prop}
variable {L : OpenTuring.SetTheory.Membership.ModelWithSchemas (ZFCModel E) E (Binary E G)} {inhabited : Nonempty V} (D : OmegaDomain L inhabited)

local notation "K" => (L.contextWithChoice inhabited)
local notation "W" => D.Points
local instance : (W)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := D.models_peano

noncomputable def clockAt (i : W) : Configuration D :=
  Configuration.decode (clock machine i 0)

theorem clockAt_zero : clockAt D 0 = ⟨0,0,0⟩ := by
  have code : (⟨0,0,0⟩ : Configuration D).code = 0 := by
    simp [Configuration.code,Arithmetic.Machine.encode,Arithmetic.pair]
  rw [clockAt,clock_zero]
  exact (congrArg (Configuration.decode (D := D)) code.symm).trans (Configuration.decode_encode _)

theorem clockAt_succ (i : W) :
    clockAt D (D.successor i) = Configuration.decode (tick machine (clockAt D i).code) := by
  rw [← D.plus_one,clockAt,clock_succ]
  rw [clockAt,Configuration.encode_decode]

/-- A graph of literal configurations in the membership language. The
coordinates are read from the arithmetic clock and packed as actual set pairs. -/
def clockGraphFormula (omega : V) : Formula V :=
  .and (.mem (.variable 0) (.named omega))
    (.ex (.ex (.ex
      (.and (.mem (.variable 2) (.named omega))
        (.and (.mem (.variable 1) (.named omega))
          (.and (.mem (.variable 0) (.named omega))
            (.and (configurationAt (.variable 2) (.variable 1) (.variable 0) (.variable 4))
              (translateFormula clockCoordinates (.named omega)
                ![.variable 3,.variable 2,.variable 1,.variable 0] Empty.elim))))))))

theorem clockGraphFormula_scope (omega : V) : Bound (clockGraphFormula omega) 2 := by
  have q : (Argument.variable (Name := V) 2).bound 5 := by change 2 < 5; decide
  have l : (Argument.variable (Name := V) 1).bound 5 := by change 1 < 5; decide
  have r : (Argument.variable (Name := V) 0).bound 5 := by change 0 < 5; decide
  have z : (Argument.variable (Name := V) 4).bound 5 := by change 4 < 5; decide
  refine ⟨⟨Nat.zero_lt_succ _,trivial⟩,⟨⟨q,trivial⟩,⟨⟨l,trivial⟩,⟨⟨r,trivial⟩,
    configurationAt_scope q l r z,?_⟩⟩⟩⟩
  apply translateFormula_scope (region := .named omega) _ trivial _ (fun x => x.elim)
  intro j
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> simp [Argument.bound]

theorem clockGraphFormula_eval (env : Nat → V) :
    eval E G id (clockGraphFormula D.omega) env ↔
      ∃ h : E (env 0) D.omega, (clockAt D ⟨env 0,h⟩).setCode = env 1 := by
  have arithmetic (q l r : V) (hq : E q D.omega) (hl : E l D.omega) (hr : E r D.omega)
      (hi : E (env 0) D.omega) :
      let values : Fin 4 → W := ![⟨env 0,hi⟩,⟨q,hq⟩,⟨l,hl⟩,⟨r,hr⟩]
      eval E G id (translateFormula clockCoordinates (.named D.omega)
        ![.variable 3,.variable 2,.variable 1,.variable 0] Empty.elim)
        (pushValue (pushValue (pushValue env q) l) r) ↔
        clock (M := W) machine ⟨env 0,hi⟩ 0 = Arithmetic.Machine.encode (M := W)
          (⟨q,hq⟩ : W) (⟨l,hl⟩ : W) (⟨r,hr⟩ : W) := by
    intro values
    have correct (i : Fin 4) :
        (![(Argument.variable 3 : Argument V),.variable 2,.variable 1,.variable 0] i).value id
          (pushValue (pushValue (pushValue env q) l) r) = (values i).val := by
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
    exact (translateFormula_eval D _ _ _ _ _ values Empty.elim rfl correct (fun x => x.elim)).trans
      (clockCoordinates_eval ..)
  constructor
  · rintro ⟨hi,q,l,r,hq,hl,hr,ordered,computation⟩
    have coded := (configurationAt_eval id _ _ _ _ _).mp ordered
    let c : Configuration D := ⟨⟨q,hq⟩,⟨l,hl⟩,⟨r,hr⟩⟩
    have exactCode : (clockAt D ⟨env 0,hi⟩) = c := by
      simp only [clockAt]
      rw [(arithmetic q l r hq hl hr hi).mp computation]
      exact Configuration.decode_encode c
    exact ⟨hi,exactCode.symm ▸ ((c.encodes_set _).mp coded).symm⟩
  · rintro ⟨hi,eq⟩
    let c := clockAt D ⟨env 0,hi⟩
    refine ⟨hi,c.state.val,c.left.val,c.right.val,c.state.property,c.left.property,c.right.property,
      (configurationAt_eval id _ _ _ _ _).mpr ((c.encodes_set _).mpr eq.symm),?_⟩
    exact (arithmetic _ _ _ c.state.property c.left.property c.right.property hi).mpr
      ((Configuration.encode_decode (clock (M := W) machine ⟨env 0,hi⟩ 0)).symm)

private theorem bitFlag (n : Nat) : (Nat.mod n 2 == 1).toNat = Nat.mod n 2 := by
  rcases (show Nat.mod n 2 = 0 ∨ Nat.mod n 2 = 1 from Nat.mod_two_eq_zero_or_one n) with h | h <;> simp [h]

theorem tick_move (s : Configuration D) (q : Fin 276) (read : Bool)
    (state : s.state = (q.val : W)) (input : remIn s.right 2 = D.bitValue read) :
    Configuration.decode (D := D) (tick machine s.code) =
      D.moveResult s (sourceWrites q read) (sourceMovesRight q read) (sourceTarget q read) := by
  classical
  let row := sourceRow q read
  have guard : s.state < (276 : W) := (D.lt_numeral_iff s.state 276).mpr ⟨q.val,q.isLt,state⟩
  have lookup : digit machine.table s.state s.right = (row : W) := by
    rw [state,digit_at_row machine,input]
    cases read
    · simpa [bitValue, row, Machine.rowCode] using congrArg (fun n : Nat => (n : W)) (sourceRow_lookup q false)
    · simpa [bitValue, row, Machine.rowCode] using congrArg (fun n : Nat => (n : W)) (sourceRow_lookup q true)
  have wb : D.bitValue (Nat.mod (Nat.div row 2) 2 == 1) = Nat.mod (Nat.div row 2) 2 := by
    rw [D.bitValue_cast,bitFlag]
  have parity : remIn (row : W) 2 = 1 ↔ Nat.mod row 2 = 1 := by
    rw [← Nat.cast_two,remIn_cast]
    exact Nat.cast_eq_one
  have twice : (2 : W) * 2 = 4 := by
    exact_mod_cast (show (2 : Nat) * 2 = 4 from rfl)
  have next : divIn (row : W) 4 = Nat.div row 4 := by
    simpa only [Nat.cast_ofNat] using divIn_cast (M := W) row 4
  have write : remIn (divIn (row : W) 2) 2 = D.bitValue (Nat.mod (Nat.div row 2) 2 == 1) := by
    rw [wb]
    have first := divIn_cast (M := W) row 2
    have second := remIn_cast (M := W) (Nat.div row 2) 2
    simpa only [Nat.cast_ofNat] using (congrArg (fun x => remIn x ((2 : Nat) : W)) first).trans second
  have unfoldTick :
      tick machine s.code =
        if remIn (row : W) 2 = 1 then
          Arithmetic.Machine.encode (divIn (row : W) 4) (2*s.left+remIn (divIn (row : W) 2) 2) (divIn s.right 2)
        else
          Arithmetic.Machine.encode (divIn (row : W) 4) (divIn s.left 2)
            (4*divIn s.right 2+2*remIn (divIn (row : W) 2) 2+remIn s.left 2) := by
    have working : machine.workingStates = 276 := rfl
    simp only [tick,working,Configuration.code,Arithmetic.Machine.encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair,
      Nat.cast_ofNat,guard,↓reduceIte,lookup]
  rw [unfoldTick]
  change _ = D.moveResult s _ (Nat.mod row 2 == 1) _
  simp only [parity,next,write,moveResult,sourceWrites_eq,sourceTarget_eq,← show row = sourceRow q read from rfl,beq_iff_eq]
  split
  · simp only [Configuration.decode,Arithmetic.Machine.encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair,add_comm]
  · simp only [Configuration.decode,Arithmetic.Machine.encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair]
    rw [mul_add,← mul_assoc,twice]
    rw [add_comm (2 * D.bitValue (Nat.mod (Nat.div row 2) 2 == 1)) (4 * divIn s.right 2)]
    rw [add_comm (4 * divIn s.right 2 + 2 * D.bitValue (Nat.mod (Nat.div row 2) 2 == 1)) (remIn s.left 2)]

theorem literalStep_eval (s t : Configuration D) :
    I3_276.Shared.Internal.LiteralStep E s.raw t.raw ↔
      s.state < (276 : W) ∧ Configuration.decode (D := D) (tick machine s.code) = t := by
  have rowShape (q : Fin 276) (read : Bool) :
      literal[2*q.val+(if read then 1 else 0)]?.getD 0 = sourceRow q read := by cases read <;> rfl
  constructor
  · rintro ⟨q,atQ,read,edge⟩
    have state : s.state = (q.val : W) := Subtype.ext (D.numeral_value.mp atQ)
    rw [rowShape] at edge
    obtain ⟨input,moved⟩ := (D.move_eval _ _ _ _ _ _).mp edge
    exact ⟨(D.lt_numeral_iff s.state 276).mpr ⟨q.val,q.isLt,state⟩,
      (tick_move D s q read state input).trans moved.symm⟩
  · rintro ⟨guard,moved⟩
    obtain ⟨q,hq,hState⟩ := (D.lt_numeral_iff _ _).mp guard
    obtain ⟨read,input⟩ := D.bit_read s.right
    let i : Fin 276 := ⟨q,hq⟩
    refine ⟨i,D.numeral_value.mpr (congrArg Subtype.val hState),read,?_⟩
    rw [rowShape]
    exact (D.move_eval _ _ _ _ _ _).mpr ⟨input,moved.symm.trans (tick_move D s i read hState input)⟩

noncomputable def clockGraph : ClassRelation E G :=
  ⟨fun i z => ∃ hi : E i D.omega, (clockAt D ⟨i,hi⟩).setCode = z,
    ⟨clockGraphFormula D.omega,clockGraphFormula_scope D.omega,(clockGraphFormula_eval D)⟩⟩

theorem clock_graph_exists (n : W) :
    ∃ f, FunctionOn E f ((K).succ n.val) ∧
      ∀ i z, At E f i z ↔ E i ((K).succ n.val) ∧ (clockGraph D).holds i z := by
  have desc := Definable.atom (S := (K).square) (n := 2) (clockGraph D)
    (i := 0) (j := 1) (by decide) (by decide)
  apply (K).functionOf [] desc
  · rintro i a b ⟨hi,eq⟩ ⟨_,other⟩
    exact eq.symm.trans other
  · intro i hi
    have inside := D.member_of_time_domain n i hi
    exact ⟨(clockAt D ⟨i,inside⟩).setCode,inside,rfl⟩

theorem clock_successor_matches {i : W} {c : Configuration D}
    (step : I3_276.Shared.Internal.LiteralStep E (clockAt D i).raw c.raw) :
    clockAt D (D.successor i) = c :=
  (clockAt_succ D i).trans ((literalStep_eval D _ _).mp step).2

abbrev HistorySteps (f n : V) : Prop :=
  ∀ i, E i n → ∃ next s t before after, Succ E i next ∧
    At E f i before ∧ At E f next after ∧
    ConfigurationCode E s before ∧ ConfigurationCode E t after ∧ I3_276.Shared.Internal.LiteralStep E s t

private theorem valid_history_label {n : W} {f first : V}
    (fn : FunctionOn E f ((K).succ n.val))
    (atZero : At E f (0 : W).val first)
    (blank : ConfigurationCode E ⟨(0 : W).val,(0 : W).val,(0 : W).val⟩ first)
    (steps : HistorySteps (E := E) f n.val) :
    ∀ i, E i D.omega → E i ((K).succ n.val) → ∀ z, At E f i z → (clockGraph D).holds i z := by
  have allowed := Definable.mem (N := (K).toSquareContext) (n := 3) (i := 0) (j := 1) (by decide) (by decide)
  have value := Definable.graphValue (N := (K).toSquareContext) (n := 4) (i := 3) (j := 1) (k := 0)
    (by decide) (by decide) (by decide)
  have clock := Definable.atom (S := (K).square) (n := 4) (clockGraph D) (i := 1) (j := 0)
    (by decide) (by decide)
  have assertion := allowed.implies (Definable.all (value.implies clock))
  apply (K).omega_induction D.specification [f] assertion ((K).succ n.val)
  · intro _ z hit
    let c : Configuration D := ⟨0,0,0⟩
    have same := (K).at_unique fn hit atZero
    refine ⟨(0 : W).property,?_⟩
    change (clockAt D (0 : W)).setCode = z
    rw [clockAt_zero D]
    exact ((c.encodes_set _).mp blank).symm.trans same.symm
  · intro i hi induction_ inside z hit
    have earlier := (D.successor_in_domain (n := n) hi).mp inside
    obtain ⟨j,s,t,before,after,succ,origin,target,codeS,codeT,link⟩ := steps i earlier
    have indexEq := ((K).internal_succ i j).mp succ
    subst j
    obtain ⟨source,sourceShape⟩ := D.typed_configuration codeS
    obtain ⟨dest,destShape⟩ := D.typed_configuration codeT
    rw [← sourceShape] at codeS link
    rw [← destShape] at codeT link
    have prev : (clockGraph D).holds i before :=
      induction_ (((K).mem_succ _ _).mpr (Or.inl earlier)) before origin
    obtain ⟨ini,sourceCode⟩ := prev
    have configEq := D.typed_code_unique (sourceCode.trans ((source.encodes_set _).mp codeS))
    rw [← configEq] at link
    have updated := clock_successor_matches D link
    have eq := (K).at_unique fn hit target
    exact ⟨(K).omega_succ D.specification hi,by
      change (clockAt D (D.successor ⟨i,ini⟩)).setCode = z
      rw [updated]
      exact ((dest.encodes_set _).mp codeT).symm.trans eq.symm⟩

theorem clock_halts_of_internal (h : I3_276.Shared.Internal.Halts E) :
    ∃ i : W, ¬(clockAt D i).state < (276 : W) := by
  obtain ⟨n,domain,f,z,first,finish,hn,succ,fn,empty,blank,initial,last,ending,steps⟩ := h
  let idx : W := ⟨n,((K).natObject_iff D.specification _).mp hn⟩
  have domainEq := ((K).internal_succ n domain).mp succ
  have zero := ((K).empty_unique z).mp empty
  subst domain z
  obtain ⟨c,hc,halt⟩ := ending
  obtain ⟨endState,raw⟩ := D.typed_configuration hc
  rw [← raw] at hc halt
  have label := valid_history_label D (n := idx) fn initial blank steps
    n idx.property (((K).mem_succ _ _).mpr (Or.inr rfl)) finish last
  obtain ⟨_,same⟩ := label
  have state := D.typed_code_unique (same.trans ((endState.encodes_set _).mp hc))
  exact ⟨idx,by rw [state,Subtype.ext (D.numeral_value.mp halt)]; exact D.lt_irrefl _⟩

def terminalAt : ArithmeticSemisentence 1 :=
  “i. ∃ q l r, !clockCoordinates i q l r ∧ ¬q < 276”

theorem terminalAt_eval (i : W) :
    terminalAt.Evalb ![i] ↔ ¬(clockAt D i).state < (276 : W) := by
  have readings : terminalAt.Evalb ![i] ↔
      ∃ q l r : W, clock machine i 0 = Arithmetic.Machine.encode q l r ∧ ¬q < (276 : W) := by
    simp [terminalAt,clockCoordinates_eval,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',
      Empty.eq_elim,Matrix.empty_eq,Matrix.constant_eq_singleton,numeral_eq_natCast,
      -not_lt,-exists_and_left,-exists_and_right]
  rw [readings]
  constructor
  · rintro ⟨q,l,r,eq,terminal⟩
    simpa [clockAt,Configuration.decode,eq,Arithmetic.Machine.encode] using terminal
  · intro terminal
    let c := clockAt D i
    exact ⟨c.state,c.left,c.right,(Configuration.encode_decode _).symm,terminal⟩

theorem terminal_class :
    Binary E G (fun x (_ : V) => ∃ h : E x D.omega, ¬(clockAt D ⟨x,h⟩).state < (276 : W)) :=
  D.unary_arithmetic_class terminalAt
    (fun i => ¬(clockAt D i).state < (276 : W)) (terminalAt_eval D)

theorem first_clock_halt {witness : W} (hwitness : ¬(clockAt D witness).state < (276 : W)) :
    ∃ first : W, ¬(clockAt D first).state < (276 : W) ∧
      ∀ i : W, i < first → (clockAt D i).state < (276 : W) := by
  let halted := fun x (_ : V) => ∃ h : E x D.omega, ¬(clockAt D ⟨x,h⟩).state < (276 : W)
  obtain ⟨cut,spec⟩ := L.schemas.separation halted (terminal_class D) D.omega D.omega
  have sub : OpenTuring.SetTheory.Membership.Subset (K).mem cut D.omega := fun x hx => ((spec x).mp hx).1
  have someTerminal : OpenTuring.SetTheory.Membership.NonemptySet (K).mem cut :=
    ⟨witness.val,(spec _).mpr ⟨witness.property,witness.property,hwitness⟩⟩
  obtain ⟨first,inside,least⟩ := ((K).omega_ordinal D.specification).ordered.least cut sub someTerminal
  obtain ⟨_,typed,stop⟩ := (spec first).mp inside
  refine ⟨⟨first,typed⟩,stop,fun i before => Classical.byContradiction fun nonworking => ?_⟩
  have inCut := (spec i.val).mpr ⟨i.property,i.property,nonworking⟩
  rcases least i.val inCut with eq | after
  · have same : (⟨first,typed⟩ : W) = i := Subtype.ext eq
    exact D.lt_irrefl i (same ▸ before)
  · exact D.lt_irrefl i (D.lt_trans before after)

theorem first_clock_state {first : W} (stop : ¬(clockAt D first).state < (276 : W))
    (earlier : ∀ i : W, i < first → (clockAt D i).state < (276 : W)) :
    (clockAt D first).state = (276 : W) := by
  rcases D.nat_predecessor first with rfl | ⟨i,rfl⟩
  · exact (stop (by rw [clockAt_zero D]; exact (D.lt_numeral_iff _ _).mpr ⟨0,by decide,rfl⟩)).elim
  have working := earlier i (D.lt_succ_self i)
  obtain ⟨q,hq,eq⟩ := (D.lt_numeral_iff _ _).mp working
  obtain ⟨read,bit⟩ := D.bit_read (clockAt D i).right
  let qi : Fin 276 := ⟨q,hq⟩
  have next := (clockAt_succ D i).trans (tick_move D (clockAt D i) qi read eq bit)
  have state : (clockAt D (D.successor i)).state = (sourceTarget qi read : W) := by
    rw [next]
    unfold moveResult
    split <;> rfl
  rcases Nat.eq_or_lt_of_le (sourceRow_target qi read) with equal | lower
  · rw [state,show sourceTarget qi read = 276 from equal,Nat.cast_ofNat]
  · exact (stop ((D.lt_numeral_iff _ _).mpr ⟨_,lower,state⟩)).elim

theorem internal_halts_of_clock {time : W} (h : ¬(clockAt D time).state < (276 : W)) :
    I3_276.Shared.Internal.Halts E := by
  obtain ⟨n,terminal,earlier⟩ := first_clock_halt D h
  have state := first_clock_state D terminal earlier
  obtain ⟨f,funOn,lookup⟩ := clock_graph_exists D n
  let initial := clockAt D 0
  let last := clockAt D n
  have atIndex (i : W) (hi : E i.val ((K).succ n.val)) :
      At E f i.val (clockAt D i).setCode := (lookup _ _).mpr ⟨hi,i.property,rfl⟩
  have zeroIn : E (0 : W).val ((K).succ n.val) :=
    ((K).mem_succ _ _).mpr ((D.zero_le n).imp_right (congrArg Subtype.val))
  have blank : ConfigurationCode E ⟨(0 : W).val,(0 : W).val,(0 : W).val⟩ initial.setCode := by
    have initialCode := (initial.encodes_set _).mpr rfl
    simpa only [initial,clockAt_zero D,Configuration.raw] using initialCode
  refine ⟨n.val,(K).succ n.val,f,(0 : W).val,initial.setCode,last.setCode,D.nat_object n,(K).mem_succ _,
    funOn,(K).empty_mem,blank,atIndex 0 zeroIn,atIndex n (((K).mem_succ _ _).mpr (Or.inr rfl)),
    ⟨last.raw,(last.encodes_set _).mpr rfl,D.numeral_value.mpr (congrArg Subtype.val state)⟩,?_⟩
  intro i hi
  have startIn : E i ((K).succ n.val) := ((K).mem_succ _ _).mpr (Or.inl hi)
  have typed := D.member_of_time_domain n i startIn
  let source : W := ⟨i,typed⟩
  let target := D.successor source
  have targetIn : E target.val ((K).succ n.val) := (D.successor_in_domain typed).mpr hi
  let start := clockAt D source
  let finish := clockAt D target
  exact ⟨target.val,start.raw,finish.raw,start.setCode,finish.setCode,(K).mem_succ _,
    atIndex source startIn,atIndex target targetIn,(start.encodes_set _).mpr rfl,(finish.encodes_set _).mpr rfl,
    (literalStep_eval D _ _).mpr ⟨earlier source hi,(clockAt_succ D source).symm⟩⟩

theorem internal_halts_iff_arithmetic :
    I3_276.Shared.Internal.Halts E ↔ (haltsDef machine).val.Evalb (![] : Fin 0 → W) := by
  rw [haltsDef_eval]
  exact ⟨clock_halts_of_internal D,fun ⟨time,h⟩ => internal_halts_of_clock D (time := time) h⟩

end I3_276.Clock

namespace I3_276

open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.Machine.Packed (blank)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- The set-coded history in the public statement and the arithmetic clock
describe the same run on the internal naturals of every source model. -/
theorem haltingSentence_reads_clock : OpenTuring.Theory.I3.ReadsOnOmega haltingSentence
    (OpenTuring.Arithmetic.Machine.haltsDef machine).val :=
  ⟨haltingSentence_represents.1, fun V E inhabited model env D =>
    (haltingSentence_represents.2 V E inhabited model env).trans (Clock.internal_halts_iff_arithmetic D)⟩

theorem halting_is_sigma1 :
    ∃ p : SigmaFormula, p.bound 0 ∧ RepresentsArithmetic.{0} p haltingSentence ∧
      ∀ env : Nat → Nat, p.value env ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank := by
  obtain ⟨p, scope, represents, means⟩ := haltingSentence_reads_clock.sigma_representation
    (OpenTuring.Arithmetic.Machine.haltsDef machine).sigma_prop
  exact ⟨p, scope, represents, fun env => (means env).trans (OpenTuring.Arithmetic.Machine.eval_blankHalting_iff_halts machine)⟩

theorem halting_unprovable_of_nonhalting (soundness : ArithmeticSigma1Sound.{0})
    (nonhalting : ¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank) : ¬ZFCI3Provable haltingSentence := by
  obtain ⟨p,scope,rep,meaning⟩ := halting_is_sigma1
  exact fun proof => nonhalting ((meaning _).mp (soundness p scope haltingSentence rep proof (fun _ => 0)))

end I3_276
