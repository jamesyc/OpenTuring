module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Hull

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem relativeConstructibleStage stage_in_class stages_subset)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint RelativeStage includeStage class_zf)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def conjoinAxioms (n : Nat) : List SetTheorySentence → Formula n
  | [] => .imp .bot .bot
  | σ :: tail => (rename (lower σ id Empty.elim) Fin.elim0).conjunction (conjoinAxioms n tail)

theorem conjoinAxioms_iff {M : Type} [SetStructure M] [Nonempty M] {n : Nat} (l : List SetTheorySentence) (v : Fin n → M) :
    (conjoinAxioms n l).eval (· ∈ ·) v ↔ ∀ σ ∈ l, M↓[ℒₛₑₜ] ⊧ σ := by
  induction l with
  | nil => simp [conjoinAxioms,Formula.eval]
  | cons σ l ih =>
    have empty : v ∘ (Fin.elim0 : Fin 0 → Fin n) = ![] := Subsingleton.elim _ _
    simp [conjoinAxioms,Formula.eval_conjunction,rename_eval,empty,closed_eval,ih]

attribute [local instance] stageSetStructure

/-- Any finite fragment of the ZF theory of L(X) can be added to the
particular formula reflected into the constructible hull. This supplies
the finite satisfiability needed at the compactness step. -/
theorem finite_pointed_hull {X A : V} (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (naturals : (ω : V) ⊆ cumulativeLevel height.val) (carrier : X = cumulativeLevel height.succ.val)
    (subset : A ⊆ X) (known : RelativeConstructible X A) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    let a : Point := ⟨A,known⟩
    ∀ (θ : Point), CarrierTheta C θ → ∀ (φ : Formula 2), φ.eval (· ∈ ·) ![C,a] →
      ∀ F : Finset {σ : SetTheorySentence // σ ∈ (𝗭𝗙 : SetTheory)}, ∃ (T : Point) (hc : C ∈ T) (ha : a ∈ T),
        letI : Nonempty (Domain (fun x y : Point => x ∈ y) T) := ⟨⟨C,hc⟩⟩
        IsTransitive T ∧ (∀ α : Ordinal Point, α.val ∈ T → α.val ∈ θ) ∧
        φ.eval (domainMem T) ![⟨C,hc⟩,⟨a,ha⟩] ∧
        ∀ i ∈ F, (Domain (fun x y : Point => x ∈ y) T)↓[ℒₛₑₜ] ⊧ i.val := by
  classical
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let a : Point := ⟨A,known⟩
  dsimp only
  intro θ least φ truth F
  let l := F.toList.map Subtype.val
  let formula := φ.conjunction (conjoinAxioms 2 l)
  have good : formula.eval (· ∈ ·) ![C,a] := by
    apply (Formula.eval_conjunction _ _ _ _).mpr
    refine ⟨truth,(conjoinAxioms_iff l _).mpr ?_⟩
    intro σ hσ
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hσ
    exact Theory.models Point 𝗭𝗙 i.property
  obtain ⟨b,params⟩ := OpenTuring.SetTheory.Classes.containing_parameters (![C,a] : Fin 2 → Point)
  obtain ⟨δ,bδ,win⟩ := OpenTuring.SetTheory.Classes.reflecting_stage X b
    (OpenTuring.FirstOrder.MembershipFragment.toFormula formula)
  let raw := relativeConstructibleStage X δ.val
  have cS : X ∈ raw := stages_subset X (le_of_lt bδ) X (params 0)
  have aS : A ∈ raw := stages_subset X (le_of_lt bδ) A (params 1)
  let args : Fin 2 → RelativeStage X δ := ![⟨X,cS⟩,⟨A,aS⟩]
  have names : includeStage X δ ∘ args = ![C,a] := by funext i; fin_cases i <;> rfl
  have reflects := win args
  simp only [OpenTuring.FirstOrder.MembershipFragment.toFormula_eval] at reflects
  rw [names] at reflects
  have atRaw := reflects.mpr good
  let S : Point := ⟨raw,stage_in_class X δ⟩
  let eqv : RelativeStage X δ ≃ Domain (fun x y : Point => x ∈ y) S :=
    { toFun := fun z => ⟨⟨z.val,class_mem S.property z.property⟩,z.property⟩
      invFun := fun z => ⟨z.val.val,z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have compare := OpenTuring.FirstOrder.MembershipFragment.Formula.eval_equiv eqv (domainMem raw) (domainMem S) (fun _ _ => Iff.rfl) formula args
  have converted : eqv ∘ args = (![⟨C,cS⟩,⟨a,aS⟩] : Fin 2 → Domain (fun x y : Point => x ∈ y) S) := by
    funext i; fin_cases i <;> rfl
  rw [converted] at compare
  obtain ⟨T,hc,ha,tr,bounds,copy⟩ := constructible_hull_collapse height δ closed naturals carrier subset cS aS θ least
  have combined := (copy formula).mp (compare.mp atRaw)
  have unpack := (Formula.eval_conjunction _ _ _ _).mp combined
  let _ : Nonempty (Domain (fun x y : Point => x ∈ y) T) := ⟨⟨C,hc⟩⟩
  exact ⟨T,hc,ha,tr,bounds,unpack.1,fun i hi => (conjoinAxioms_iff l _).mp unpack.2 i.val
    (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
