module
public import OpenTuring.Arithmetic.PackedClock

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Arithmetic.Machine.InternalClock
open OpenTuring.Machine.Packed hiding Configuration
open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.SetTheory.Arithmetic (At FunctionOn)
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder.Expanded.OmegaDomain
open OpenTuring.SquareRepresentation OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

def componentTest (j : Fin 3) : ArithmeticSemisentence 4 :=
  match j.val with
  | 0 => “q l r x. q = x”
  | 1 => “q l r x. l = x”
  | _ => “q l r x. r = x”

theorem componentTest_eval {M : Type} [ORingStructure M] (j : Fin 3) (q l r x : M) :
    (componentTest j).Evalb ![q,l,r,x] ↔ ![q,l,r] j = x := by
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun h => ?_) k
    · rfl
    · have eq : h = 0 := Subsingleton.elim _ _
      subst h
      rfl

def clockComponentFormula {format : RowFormat} (machine : Machine format) (j : Fin 3) : ArithmeticSemisentence 2 :=
  “i x. ∃ q l r, !((clockCoordinates machine)) i q l r ∧ !((componentTest j)) q l r x”

variable {format : RowFormat} (machine : Machine format)
variable {V : Type} {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]
variable {L : GuardedArithmeticModel E G base} {inhabited : Nonempty V} (D : OmegaDomain L inhabited)
local notation "K" => (L.squareContext inhabited)
local notation "W" => D.Points
local instance : (W)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := D.models_peano

def component (j : Fin 3) (c : Configuration D) : W := ![c.state,c.left,c.right] j

theorem clockComponentFormula_eval (j : Fin 3) (i x : W) :
    (clockComponentFormula machine j).Evalb ![i,x] ↔ component D j (clockAt machine D i) = x := by
  have reading : (clockComponentFormula machine j).Evalb ![i,x] ↔
      ∃ q l r : W, clock machine i 0 = Arithmetic.Machine.encode q l r ∧ ![q,l,r] j = x := by
    simp [clockComponentFormula,clockCoordinates_eval,componentTest_eval,
      Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Empty.eq_elim,
      Matrix.constant_eq_singleton,-exists_and_left,-exists_and_right]
  rw [reading]
  constructor
  · rintro ⟨q,l,r,code,eq⟩
    have same : clockAt machine D i = ⟨q,l,r⟩ := by
      rw [clockAt,code]
      exact Configuration.decode_encode ⟨q,l,r⟩
    exact (congrArg (component D j) same).trans eq
  · intro eq
    let c := clockAt machine D i
    exact ⟨c.state,c.left,c.right,(Configuration.encode_decode _).symm,eq⟩

/-- Reify any clock coordinate on an internally finite time domain. -/
theorem clock_component_graph (j : Fin 3) (n : W) :
    ∃ f, FunctionOn E f ((K).succ n.val) ∧ ∀ i : W,
      E i.val ((K).succ n.val) → At E f i.val (component D j (clockAt machine D i)).val := by
  let relation : ClassRelation E G :=
    ⟨fun x y => ∃ hx : E x D.omega, ∃ hy : E y D.omega,
      component D j (clockAt machine D ⟨x,hx⟩) = ⟨y,hy⟩,
      D.binary_arithmetic_class (clockComponentFormula machine j)
        (fun i x => component D j (clockAt machine D i) = x)
        (clockComponentFormula_eval machine D j)⟩
  have desc := Definable.atom (S := (K).square) (n := 2) relation
    (i := 0) (j := 1) (by decide) (by decide)
  have unique : ∀ i a b, relation.holds i a → relation.holds i b → a = b := by
    rintro i a b ⟨hi,ha,eq⟩ ⟨_,hb,eq'⟩
    exact congrArg Subtype.val (eq.symm.trans eq')
  have total : ∀ i, E i ((K).succ n.val) → ∃ y, relation.holds i y := by
    intro i hi
    have inside := D.member_of_time_domain n i hi
    let value := component D j (clockAt machine D ⟨i,inside⟩)
    exact ⟨value.val,inside,value.property,rfl⟩
  obtain ⟨f,fn,lookup⟩ := (K).functionOf [] desc unique ((K).succ n.val) total
  exact ⟨f,fn,fun i hi => (lookup _ _).mpr ⟨hi,i.property,_,rfl⟩⟩

end OpenTuring.Arithmetic.Machine.InternalClock
