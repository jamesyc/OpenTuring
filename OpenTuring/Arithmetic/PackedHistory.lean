module
public import OpenTuring.Arithmetic.PackedStep
public import OpenTuring.SetTheory.Graphs.GraphProduct

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Arithmetic.Machine.InternalClock
open OpenTuring.Machine.Packed hiding Configuration
open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.SetTheory.Arithmetic (At FunctionOn Succ)
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder.Expanded.OmegaDomain
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SquareRepresentation OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {format : RowFormat} (machine : Machine format)
variable {V : Type} {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]
variable {L : GuardedArithmeticModel E G base} {inhabited : Nonempty V} (D : OmegaDomain L inhabited)
local notation "K" => (L.squareContext inhabited)
local notation "W" => D.Points
local instance : (W)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := D.models_peano

abbrev HistorySteps (f n : V) : Prop :=
  ∀ i, E i n → ∃ j s t, Succ E i j ∧
    At E f i ((K).configurationCode s) ∧ At E f j ((K).configurationCode t) ∧
    BinaryStep E (stateEncoding machine 0).code (symbolicTable machine 0) s t

/-- Internal induction identifies every entry of a set-coded history with
the arithmetic clock, including entries at nonstandard internal times. -/
theorem valid_history_label {n : W} {f : V}
    (fn : FunctionOn E f ((K).succ n.val))
    (initial : At E f (0 : W).val ((K).configurationCode ⟨(0 : W).val,(0 : W).val,(0 : W).val⟩))
    (steps : HistorySteps machine (L := L) (inhabited := inhabited) f n.val) :
    ∀ i, E i D.omega → E i ((K).succ n.val) → ∀ z,
      At E f i z → (clockGraph machine D).holds i z := by
  have allowed := Definable.mem (N := (K)) (n := 3) (i := 0) (j := 1) (by decide) (by decide)
  have value := Definable.graphValue (N := (K)) (n := 4) (i := 3) (j := 1) (k := 0)
    (by decide) (by decide) (by decide)
  have clock := Definable.atom (S := (K).square) (n := 4) (clockGraph machine D)
    (i := 1) (j := 0) (by decide) (by decide)
  apply (K).omega_induction D.specification [f] (allowed.implies (Definable.all (value.implies clock)))
    ((K).succ n.val)
  · intro _ z hit
    refine ⟨(0 : W).property,?_⟩
    change (clockAt machine D (0 : W)).setCode = z
    rw [clockAt_zero]
    exact ((K).at_unique fn hit initial).symm
  · intro i hi induction_ inside z hit
    have earlier := (D.successor_in_domain (n := n) hi).mp inside
    obtain ⟨j,s,t,next,origin,target,edge⟩ := steps i earlier
    have indexEq := ((K).internal_succ i j).mp next
    subst j
    obtain ⟨ini,sourceCode⟩ :=
      induction_ (((K).mem_succ _ _).mpr (Or.inl earlier)) _ origin
    have source : (clockAt machine D ⟨i,ini⟩).raw = s := (K).configurationCode_injective sourceCode
    rw [← source] at edge
    have updated : (clockAt machine D (D.successor ⟨i,ini⟩)).raw = t :=
      (congrArg Configuration.raw (clockAt_succ machine D ⟨i,ini⟩)).trans
        ((binaryStep_raw_eval machine D _ _).mp edge).2.symm
    refine ⟨(K).omega_succ D.specification hi,?_⟩
    exact (congrArg (K).configurationCode updated).trans ((K).at_unique fn hit target).symm

abbrev PackedHistory : Prop :=
  HaltingHistory E (BinaryStep E (stateEncoding machine 0).code (symbolicTable machine 0))
    (BlankStart E 0) (MissingBinaryRow E (stateEncoding machine 0).code (symbolicTable machine 0))

/-- The literal three-graph history implies a terminal arithmetic clock
state inside the very same ZF model. -/
theorem clock_halts_of_history (h : PackedHistory machine (E := E)) :
    ∃ i : W, ¬(clockAt machine D i).state < (machine.workingStates : W) := by
  obtain ⟨n,domain,z,qs,ls,rs,hn,succ,empty,fq,fl,fr,initial,steps,last⟩ := h
  let time : W := ⟨n,((K).natObject_iff D.specification _).mp hn⟩
  have domainEq := ((K).internal_succ n domain).mp succ
  have zero := ((K).empty_unique z).mp empty
  subst domain z
  obtain ⟨f,fn,lookup⟩ := (K).triple_functions fq fl fr
  obtain ⟨q,l,r,aq,al,ar,blank⟩ := initial
  change q = (K).empty ∧ l = (K).empty ∧ r = (K).empty at blank
  obtain ⟨rfl,rfl,rfl⟩ := blank
  have atZero : At E f (0 : W).val ((K).configurationCode ⟨(0 : W).val,(0 : W).val,(0 : W).val⟩) :=
    (lookup _ _).mpr ⟨_,_,_,aq,al,ar,rfl⟩
  have transitions : HistorySteps machine (L := L) (inhabited := inhabited) f n := by
    intro i hi
    obtain ⟨j,next,q,l,r,q',l',r',aq,al,ar,bq,bl,br,edge⟩ := steps i hi
    exact ⟨j,⟨q,l,r⟩,⟨q',l',r'⟩,next,(lookup _ _).mpr ⟨q,l,r,aq,al,ar,rfl⟩,
      (lookup _ _).mpr ⟨q',l',r',bq,bl,br,rfl⟩,edge⟩
  obtain ⟨q,l,r,aq,al,ar,label,read,tail,missing,state,_⟩ := last
  have endAt := (lookup _ _).mpr ⟨q,l,r,aq,al,ar,rfl⟩
  obtain ⟨_,code⟩ := valid_history_label machine D (n := time) fn atZero transitions
    n time.property (((K).mem_succ _ _).mpr (Or.inr rfl)) _ endAt
  have same : (clockAt machine D time).raw = ⟨q,l,r⟩ := (K).configurationCode_injective code
  have stateEq : (clockAt machine D time).state = (label.val : W) := by
    apply Subtype.ext
    exact (congrArg Internal.Configuration.state same).trans (D.numeral_value.mp state)
  have inactive : ¬label.val < machine.workingStates := by
    intro active
    unfold symbolicTable at missing
    split at missing
    next noneFound =>
      unfold Machine.row? at noneFound
      rw [dite_eq_left active] at noneFound
      contradiction
    · contradiction
  refine ⟨time,fun active => ?_⟩
  obtain ⟨i,hi,eq⟩ := (D.lt_numeral_iff _ _).mp active
  have labelEq : label.val = i := Nat.cast_inj.mp (stateEq.symm.trans eq)
  exact inactive (labelEq.symm ▸ hi)

end OpenTuring.Arithmetic.Machine.InternalClock
