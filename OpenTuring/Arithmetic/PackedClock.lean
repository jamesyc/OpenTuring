module
public import OpenTuring.Arithmetic.DefinableClasses
public import OpenTuring.Arithmetic.StandardRun
public import OpenTuring.Logic.PackedHaltingFormula

open OpenTuring.Logic.Membership
@[expose] public section

/-! The internal arithmetic clock for any packed machine with any row format.
The construction is uniform in the packed transition table and works in
the internal natural numbers of an arbitrary ZF model. -/

namespace OpenTuring.Arithmetic.Machine.InternalClock
variable {format : OpenTuring.Machine.Packed.RowFormat} (machine : OpenTuring.Machine.Packed.Machine format)
open OpenTuring.Arithmetic.Machine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

/-- Decode the clock result at one internal arithmetic index. -/
def clockCoordinates : ArithmeticSemisentence 4 :=
  “i q l r. ∃ code, !((clockBlueprint machine).resultDef) code i 0 ∧ !pair₃Def code q l r”

theorem clockCoordinates_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (i q l r : M) :
    (clockCoordinates machine).Evalb ![i,q,l,r] ↔ clock machine i (0 : M) = encode q l r := by
  simp [clockCoordinates,clock_eval,pair₃_defined.iff,encode,Semiformula.eval_rew,Function.comp_def,
    Matrix.comp_vecCons',Empty.eq_elim,Matrix.empty_eq,Matrix.constant_eq_singleton]

end OpenTuring.Arithmetic.Machine.InternalClock

namespace OpenTuring.Arithmetic.Machine.InternalClock
variable {format : OpenTuring.Machine.Packed.RowFormat} (machine : OpenTuring.Machine.Packed.Machine format)

open OpenTuring.Machine.Packed hiding Configuration
open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.SetTheory.Arithmetic (At FunctionOn Succ)
open OpenTuring.Logic.FirstOrder.Internal (ConfigurationCode)
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder.Expanded.OmegaDomain
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.SquareRepresentation OpenTuring.Arithmetic.Machine

variable {V : Type} {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]
variable {L : GuardedArithmeticModel E G base} {inhabited : Nonempty V} (D : OmegaDomain L inhabited)

local notation "K" => (L.squareContext inhabited)
local notation "W" => D.Points
local instance : (W)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := D.models_peano

noncomputable def clockAt (i : W) : Configuration D :=
  Configuration.decode (clock machine i 0)

theorem clockAt_zero : clockAt machine D 0 = ⟨0,0,0⟩ := by
  have code : (⟨0,0,0⟩ : Configuration D).code = 0 := by
    simp [Configuration.code,Arithmetic.Machine.encode,Arithmetic.pair]
  rw [clockAt,clock_zero]
  exact (congrArg (Configuration.decode (D := D)) code.symm).trans (Configuration.decode_encode _)

theorem clockAt_succ (i : W) :
    clockAt machine D (D.successor i) = Configuration.decode (tick machine (clockAt machine D i).code) := by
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
              (translateFormula (clockCoordinates machine) (.named omega)
                ![.variable 3,.variable 2,.variable 1,.variable 0] Empty.elim))))))))

theorem clockGraphFormula_scope (omega : V) : Bound (clockGraphFormula machine omega) 2 := by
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
    eval E G id (clockGraphFormula machine D.omega) env ↔
      ∃ h : E (env 0) D.omega, (clockAt machine D ⟨env 0,h⟩).setCode = env 1 := by
  have arithmetic (q l r : V) (hq : E q D.omega) (hl : E l D.omega) (hr : E r D.omega)
      (hi : E (env 0) D.omega) :
      let values : Fin 4 → W := ![⟨env 0,hi⟩,⟨q,hq⟩,⟨l,hl⟩,⟨r,hr⟩]
      eval E G id (translateFormula (clockCoordinates machine) (.named D.omega)
        ![.variable 3,.variable 2,.variable 1,.variable 0] Empty.elim)
        (pushValue (pushValue (pushValue env q) l) r) ↔
        clock (M := W) machine ⟨env 0,hi⟩ 0 = Arithmetic.Machine.encode (M := W)
          (⟨q,hq⟩ : W) (⟨l,hl⟩ : W) (⟨r,hr⟩ : W) := by
    intro values
    have correct (i : Fin 4) :
        (![(Argument.variable 3 : Argument V),.variable 2,.variable 1,.variable 0] i).value
          id (pushValue (pushValue (pushValue env q) l) r) = (values i).val := by
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
    exact (translateFormula_eval D _ _ _ _ _ values Empty.elim rfl correct (fun x => x.elim)).trans
      (clockCoordinates_eval machine ..)
  constructor
  · rintro ⟨hi,q,l,r,hq,hl,hr,ordered,computation⟩
    have coded := (configurationAt_eval id _ _ _ _ _).mp ordered
    let c : Configuration D := ⟨⟨q,hq⟩,⟨l,hl⟩,⟨r,hr⟩⟩
    have exactCode : (clockAt machine D ⟨env 0,hi⟩) = c := by
      simp only [clockAt]
      rw [(arithmetic q l r hq hl hr hi).mp computation]
      exact Configuration.decode_encode c
    exact ⟨hi,exactCode.symm ▸ ((c.encodes_set _).mp coded).symm⟩
  · rintro ⟨hi,eq⟩
    let c := clockAt machine D ⟨env 0,hi⟩
    refine ⟨hi,c.state.val,c.left.val,c.right.val,c.state.property,c.left.property,c.right.property,
      (configurationAt_eval id _ _ _ _ _).mpr ((c.encodes_set _).mpr eq.symm),?_⟩
    exact (arithmetic _ _ _ c.state.property c.left.property c.right.property hi).mpr
      ((Configuration.encode_decode (clock (M := W) machine ⟨env 0,hi⟩ 0)).symm)

noncomputable def clockGraph : ClassRelation E G :=
  ⟨fun i z => ∃ hi : E i D.omega, (clockAt machine D ⟨i,hi⟩).setCode = z,
    ⟨clockGraphFormula machine D.omega,clockGraphFormula_scope machine D.omega,
      clockGraphFormula_eval machine D⟩⟩

theorem clock_graph_exists (n : W) :
    ∃ f, FunctionOn E f ((K).succ n.val) ∧
      ∀ i z, At E f i z ↔ E i ((K).succ n.val) ∧ (clockGraph machine D).holds i z := by
  have desc := Definable.atom (S := (K).square) (n := 2) (clockGraph machine D)
    (i := 0) (j := 1) (by decide) (by decide)
  apply (K).functionOf [] desc
  · rintro i a b ⟨hi,eq⟩ ⟨_,other⟩
    exact eq.symm.trans other
  · intro i hi
    have inside := D.member_of_time_domain n i hi
    exact ⟨(clockAt machine D ⟨i,inside⟩).setCode,inside,rfl⟩

end OpenTuring.Arithmetic.Machine.InternalClock
