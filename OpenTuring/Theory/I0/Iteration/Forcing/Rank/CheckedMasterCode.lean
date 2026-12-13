module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.CheckedPower
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.DiagonalWitness
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterPowerLift

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Y k : V} (d : DiagonalGround Y k)
local notation "A" => ConstructiblePoint Y
local notation "B" => ExtendedPoint Y k

private theorem check_function_action {P Q Z : Type} [SetStructure Q] [SetStructure Z]
    [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty Z] [Z↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (check : MembershipEndEmbedding Q Z) {code domainSet : Q} (fn : code ∈ domainSet ^ domainSet)
    (f : P → Q) (j : P → P) (lifted : P → Z) (domain : P → Prop)
    (checks : ∀ s, lifted s = check.toEmbedding (f s))
    (reads : ∀ s, domain s → (⟨f s,f (j s)⟩ₖ : Q) ∈ code) :
    ∃ K : Z, ∀ s, domain s → value K (lifted s) = lifted (j s) := by
  letI := IsFunction.of_mem (check.map_function fn)
  refine ⟨check.toEmbedding code,fun s hs => ?_⟩
  rw [checks s,checks (j s)]
  exact value_of_entry ((check.edge_iff code _ _).mpr (reads s hs))

/-- The checked copy of the old diagonal code acts on checked
subsets of the carrier in the larger generic. Its action is the
original map's action, read through the same-generic inclusion. -/
theorem DiagonalGround.checked_master_code [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [B↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    let e := d.inclusion
    let f := e.toEmbedding
    ∀ (j : A → A), (∀ s ∈ ℘ (basePoint Y), At (fun a b : V => a ∈ b) k s.val (j s).val) →
      ∀ {P order one : A}, ∀ (law : Iteration.OrderLaws P order one)
        (H : GroundGeneric (f P) (Refines (f order))),
        let G := e.restrictGeneric H
        let big := e.map_order_laws law
        letI := generic_extension_zf law.2.1 G law.1 law.2.2.1 law.2.2.2
        letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
        let p := check law.2.1 G law.1 one
        let q := check big.2.1 H big.1 (f one)
        ∀ L : MembershipEndEmbedding (GenericExtension law.2.1 G law.1) (GenericExtension big.2.1 H big.1),
          (∀ s : A, L.toEmbedding (p s) = q (f s)) →
          ∃ K : GenericExtension big.2.1 H big.1,
            ∀ s ∈ ℘ (basePoint Y), value K (L.toEmbedding (p s)) = L.toEmbedding (p (j s)) := by
  let e := d.inclusion
  let f := e.toEmbedding
  let C := basePoint Y
  let code : B := ⟨k,extension_has_parameter Y k⟩
  dsimp only
  intro j reads P order one law H L checks
  let big := e.map_order_laws law
  letI := generic_extension_zf big.2.1 H big.1 big.2.2.1 big.2.2.2
  let q := checkEmbedding big.2.1 H big.1 big.2.2.1 big.2.2.2
  have agreement (x : V) (hx : x ⊆ Y) :=
    Iff.intro (extension_contains_class d.transitive k) (d.subsets x hx)
  have equal : (℘ C).val = (℘ (f C)).val := (extension_power_agreement Y k).mpr agreement
  have fn : code ∈ (℘ (f C)) ^ (℘ (f C)) := (class_function_iff _ _ _).mpr
    (by rw [← equal]; exact d.graph)
  refine check_function_action q fn f j _ (fun s => s ∈ ℘ C) checks (fun s hs => ?_)
  apply (at_iff_mem_kpair _ _ _).mp
  apply (class_at_iff code (f s) (f (j s))).mpr
  have projection (x : A) : (f x).val = x.val := d.inclusion_value x
  change At (fun a b : V => a ∈ b) k (f s).val (f (j s)).val
  rw [projection s,projection (j s)]
  exact reads s hs

end OpenTuring.SetTheory.Forcing
