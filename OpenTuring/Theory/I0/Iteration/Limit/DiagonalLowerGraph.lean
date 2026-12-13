module
public import OpenTuring.Theory.I0.Iteration.Limit.NoNewDiagonalSubsets

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment
open OpenTuring.FirstOrder.MembershipFragment (Formula)

open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ W X U g s square Y : V}
variable (w : Witness height κ W X U g) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (first : znth s 0 = (⟨U,g⟩ₖ : V))
variable (each : ∀ n ∈ (ω : V), IterationState height W X (znth s n) ∧ Advances X (znth s n) (znth s (succ n)))
variable (ident : ∀ x, AmbientCollapsed X s x ↔ RelativeConstructible Y x)
local notation "A" => ConstructiblePoint X
local notation "B" => ConstructiblePoint Y

include w closed clock pairs onto each ident in
theorem Witness.constructible_limit_leg {n : V} (hn : n ∈ (ω : V)) :
    ∃ f : A → B, (∀ a z, LimitValueAt X s n a.val z ↔ z = (f a).val) ∧
      ∀ {k : Nat} (φ : Formula k) (e : Fin k → A), φ.eval (· ∈ ·) e ↔ φ.eval (· ∈ ·) (f ∘ e) := by
  let leg (P : V → Prop) := ∃ f : A → Subtype P, (∀ a z, LimitValueAt X s n a.val z ↔ z = (f a).val) ∧
    ∀ {k : Nat} (φ : Formula k) (e : Fin k → A),
      φ.eval (· ∈ ·) e ↔ φ.eval (fun x y : Subtype P => x.val ∈ y.val) (f ∘ e)
  have old : leg (AmbientCollapsed X s) := w.first_limit_elementary closed clock pairs onto each hn
  change leg (RelativeConstructible Y)
  have same : AmbientCollapsed X s = RelativeConstructible Y := funext fun z => propext (ident z)
  exact same ▸ old

theorem firstOrder_across {M N : Type} [SetStructure M] [SetStructure N] [Nonempty M] [Nonempty N] (f : M → N)
    (elem : ∀ {n : Nat} (φ : Formula n) (v : Fin n → M), φ.eval (· ∈ ·) v ↔ φ.eval (· ∈ ·) (f ∘ v))
    {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → M) : φ.Evalb v ↔ φ.Evalb (f ∘ v) := by
  let test := lower φ id Empty.elim
  have read (D : Type) [SetStructure D] (x : Fin n → D) : test.eval (· ∈ ·) x ↔ φ.Evalb x := by
    simpa only [test,Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower_eval φ id Empty.elim x
  exact (read M v).symm.trans ((elem test v).trans (read N _))

include w closed clock pairs onto first each ident in
/-- The finite measures send each lower graph to its successor. Hence
its first-limit value represents the diagonal on the entire image of
the lower rank, including points represented at a later stage. -/
theorem Witness.diagonal_reads_limit_seed [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [B↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (carrier : LimitValueAt X s 0 X Y) (tr : IsTransitive Y)
    (f : A → B) (legs : ∀ a z, LimitValueAt X s 0 a.val z ↔ z = (f a).val)
    (preserves : ∀ {n : Nat} (φ : Formula n) (v : Fin n → A), φ.eval (· ∈ ·) v ↔ φ.eval (· ∈ ·) (f ∘ v))
    (j : B → B) (diagonal : ∀ x z, DiagonalAt X s x.val z ↔ z = (j x).val) :
    let low := ⋃ˢ basePoint X
    let seed : A := ⟨g,w.proper⟩
    ∀ x ∈ f low, At (fun a b : B => a ∈ b) (f seed) x (j x) := by
  let low := ⋃ˢ basePoint X
  let seed : A := ⟨g,w.proper⟩
  have lowVal : low.val = W := w.lowerPoint_val
  have lowFirst : LimitValueAt X s 0 W (f low).val := lowVal ▸ (legs low _).mpr rfl
  have lowIn : low ∈ basePoint X := by
    change low.val ∈ X
    rw [lowVal,w.carrier_eq_power_lower]
    exact self_mem_power W
  have carrierIn : (f low).val ∈ Y := by
    have present : (f low).val ∈ (f (basePoint X)).val := (preserves (.mem 0 1 : Formula 2) ![low,basePoint X]).mp lowIn
    exact (congrArg (fun z : V => (f low).val ∈ z) ((legs (basePoint X) _).mp carrier)).mpr present
  let seedAt (n : V) := kpair.π₂ (znth s n)
  have dSeed : ℒₛₑₜ-function₁[V] seedAt := by unfold seedAt; definability
  have begin : seedAt 0 = g := by simp only [seedAt,first,kpair.π₂_kpair]
  have seedFirst : LimitValueAt X s 0 (seedAt 0) (f seed).val := begin.symm ▸ (legs seed _).mpr rfl
  have lowRun := w.limit_value_along closed clock pairs onto each zero_mem_ω (fun _ : V => W) (DefinableFunction.const W)
    (fun _ _ _ => lowVal ▸ low.property) (fun n hn _ => by
      let state := (each n hn).1.2.choose_spec
      have read := state.classMap_at low
      rw [show state.classMap low = low from state.classMap_lower] at read
      exact lowVal ▸ read) lowFirst
  have seedRun := w.limit_value_along closed clock pairs onto each zero_mem_ω seedAt dSeed
    (fun n hn _ => (each n hn).1.2.choose_spec.proper) (fun n hn _ => (each n hn).2.2.1) seedFirst
  dsimp only
  intro x hx
  obtain ⟨n,hn,above,u,hu,atX⟩ := w.image_carrier_covered closed clock pairs onto each zero_mem_ω carrier
    (tr.transitive (f low).val carrierIn x.val hx)
  let state := (each n hn).1.2.choose_spec
  let a : A := ⟨u,class_mem (base_in_class X) hu⟩
  have small := (w.limit_value_membership closed clock pairs onto each hn a.property (lowVal ▸ low.property) atX (lowRun n hn above)).mp hx
  let b := state.classMap a
  let graph : A := ⟨seedAt n,state.proper⟩
  have step : At (fun a b : A => a ∈ b) graph a b :=
    (class_at_iff graph a b).mpr ((at_iff_mem_kpair _ _ _).mpr ((state.restriction.map_iff small).mp (state.classMap_at a)))
  obtain ⟨leg,read,el⟩ := w.constructible_limit_leg closed clock pairs onto each ident hn
  have old : leg graph = f seed := Subtype.ext ((read graph _).mp (seedRun n hn above)).symm
  have input : leg a = x := Subtype.ext ((read a _).mp atX).symm
  have output : leg b = j x := Subtype.ext ((diagonal x (leg b).val).mp
    ⟨n,hn,a.val,b.val,atX,state.classMap_at a,(read b _).mpr rfl⟩)
  have transferred := (OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff (leg ∘ ![graph,a,b])).mp
    ((firstOrder_across leg el atDef ![graph,a,b]).mp ((OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff ![graph,a,b]).mpr step))
  change At (fun a b : B => a ∈ b) (leg graph) (leg a) (leg b) at transferred
  simpa only [old,input,output] using transferred

end OpenTuring.Theory.I0.Iteration
