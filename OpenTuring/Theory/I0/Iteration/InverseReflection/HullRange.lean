module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.CarrierCollapse
public import OpenTuring.Theory.I0.Iteration.InverseReflection.GenericHull

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Forcing OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] noncomputable def checkSetEquiv (j : MembershipEndEmbedding V M) (D : V) :
    Domain (fun a b : V => a ∈ b) D ≃ Domain (fun a b : M => a ∈ b) (j.toEmbedding D) :=
  Equiv.ofBijective (fun x => (⟨j.toEmbedding x.val,(j.mem_iff _ _).mpr x.property⟩ : Domain (fun a b : M => a ∈ b) (j.toEmbedding D)))
    ⟨fun a b eq => Subtype.ext (j.toEmbedding.injective (congrArg Subtype.val eq)),fun z => by
      obtain ⟨x,hx,eq⟩ := (j.mem_image_iff z.val D).mp z.property
      exact ⟨⟨x,hx⟩,Subtype.ext eq.symm⟩⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem checkSetEquiv_mem (j : MembershipEndEmbedding V M) (D : V)
    (a b : Domain (fun x y : V => x ∈ y) D) :
    domainMem D a b ↔ domainMem (j.toEmbedding D) (checkSetEquiv j D a) (checkSetEquiv j D b) :=
  (j.mem_iff _ _).symm

/-- Represent the generic elementary range by an actual set chart in
the extension. The larger set D and both chart evaluations have their
given ground membership. -/
theorem realized_elementary_range (j : MembershipEndEmbedding V M) {A C D q : V} (chart : q ∈ D ^ C)
    {f : M} (fn : f ∈ (j.toEmbedding C) ^ (j.toEmbedding A))
    (old : Domain (fun x y : V => x ∈ y) A → Domain (fun x y : V => x ∈ y) C)
    (evaluates : ∀ x, value f (j.toEmbedding x.val) = j.toEmbedding (old x).val)
    (elementary :
      let point (x : Domain (fun a b : V => a ∈ b) A) : Domain (fun a b : V => a ∈ b) D :=
        ⟨value q (old x).val,(mem_of_mem_functions chart (function_value_entry chart (old x).property)).2⟩
      let H := Set.range point
      ∀ {n : Nat} (φ : Formula n) (v : Fin n → H),
        φ.eval (fun a b : H => a.val.val ∈ b.val.val) v ↔ φ.eval (domainMem D) (Subtype.val ∘ v)) :
    let inc := j.toEmbedding
    let g := compose f (inc q)
    let H := range g
    ∃ (sub : H ⊆ inc D), g ∈ H ^ inc A ∧
      (∀ y, y ∈ H ↔ ∃ a : Domain (fun x y : V => x ∈ y) A, y = inc (value q (old a).val)) ∧
      let lift (x : Domain (fun a b : M => a ∈ b) H) : Domain (fun a b : M => a ∈ b) (inc D) := ⟨x.val,sub _ x.property⟩
      ∀ {n : Nat} (φ : Formula n) (v : Fin n → Domain (fun a b : M => a ∈ b) H),
        φ.eval (domainMem H) v ↔ φ.eval (domainMem (inc D)) (lift ∘ v) := by
  let inc := j.toEmbedding
  let g := compose f (inc q)
  let H := range g
  let src := Domain (fun x y : V => x ∈ y) A
  let target := Domain (fun x y : V => x ∈ y) D
  let point (x : src) : target := ⟨value q (old x).val,(mem_of_mem_functions chart (function_value_entry chart (old x).property)).2⟩
  let R := Set.range point
  have qfn := j.map_function chart
  have gfn := compose_function fn qfn
  have sub : H ⊆ inc D := range_subset_of_mem_function gfn
  have hit (a : src) : (⟨inc a.val,inc (point a).val⟩ₖ : M) ∈ g := by
    apply kpair_mem_compose_iff.mpr
    have first := function_value_entry fn ((j.mem_iff _ _).mpr a.property)
    rw [evaluates a] at first
    exact ⟨_,first,(j.edge_iff _ _ _).mpr (function_value_entry chart (old a).property)⟩
  have read (y : M) : y ∈ H ↔ ∃ a : src, y = inc (point a).val := by
    constructor
    · intro hy
      obtain ⟨x,edge⟩ := mem_range_iff.mp hy
      obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff x A).mp (mem_of_mem_functions gfn edge).1
      letI := IsFunction.of_mem gfn
      exact ⟨⟨a,ha⟩,IsFunction.unique edge (hit ⟨a,ha⟩)⟩
    · rintro ⟨a,rfl⟩
      exact mem_range_of_kpair_mem (hit a)
  let send (x : R) : Domain (fun a b : M => a ∈ b) H :=
    ⟨inc x.val.val,(read _).mpr (by obtain ⟨a,eq⟩ := x.property; exact ⟨a,congrArg (fun t : target => inc t.val) eq.symm⟩)⟩
  have surj : Function.Surjective send := by
    intro p
    obtain ⟨a,eq⟩ := (read p.val).mp p.property
    exact ⟨⟨point a,a,rfl⟩,Subtype.ext eq.symm⟩
  let iso := Equiv.ofBijective send ⟨fun x y eq => Subtype.ext (Subtype.ext (inc.injective (congrArg Subtype.val eq))),surj⟩
  let whole := checkSetEquiv j D
  let lift (x : Domain (fun a b : M => a ∈ b) H) : Domain (fun a b : M => a ∈ b) (inc D) := ⟨x.val,sub _ x.property⟩
  refine ⟨sub,mem_function_range_of_mem_function gfn,read,fun φ v => ?_⟩
  let a := iso.symm ∘ v
  have back : iso ∘ a = v := funext fun i => iso.apply_symm_apply (v i)
  have image : whole ∘ (Subtype.val ∘ a) = lift ∘ v := by
    funext i
    apply Subtype.ext
    change (iso (iso.symm (v i))).val = (v i).val
    exact congrArg (fun t : Domain (fun a b : M => a ∈ b) H => t.val) (iso.apply_symm_apply (v i))
  have fromR := Formula.eval_equiv iso (fun x y : R => x.val.val ∈ y.val.val) (domainMem H) (fun x y => (j.mem_iff _ _).symm) φ a
  have fromD := Formula.eval_equiv whole (domainMem D) (domainMem (inc D)) (fun x y => (j.mem_iff _ _).symm) φ (Subtype.val ∘ a)
  rw [back] at fromR
  rw [image] at fromD
  exact fromR.symm.trans ((elementary φ a).trans fromD)

end OpenTuring.Theory.I0.Iteration.InverseReflection
