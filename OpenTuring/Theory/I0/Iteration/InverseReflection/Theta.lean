module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.InverseReflection.FiniteHull

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage relativeConstructibleStage_defines stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf containing_parameters)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local instance] stageSetStructure

private def hullFactsDef : SetTheorySemisentence 4 :=
  “T C γ θ. !IsTransitive.dfn T ∧ !IsTransitive.dfn C ∧ C ∈ T ∧ γ ∈ T ∧ (∃ N ∈ T, !isω N) ∧
    ∀ a ∈ T, !IsOrdinal.dfn a → a ∈ θ”

private theorem hullFacts_eval (T C γ θ : V) : hullFactsDef.Evalb ![T,C,γ,θ] ↔
    IsTransitive T ∧ IsTransitive C ∧ C ∈ T ∧ γ ∈ T ∧ (ω : V) ∈ T ∧ ∀ a ∈ T, IsOrdinal a → a ∈ θ := by
  simp [hullFactsDef,IsTransitive.defined.iff,IsOrdinal.defined.iff,ω.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem quoted {M : Type} [SetStructure M] {n : Nat} (σ : SetTheorySemisentence n) (v : Fin n → M) :
    (lower σ id Empty.elim).eval (· ∈ ·) v ↔ σ.Evalb v := by
  simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower_eval σ id Empty.elim v

private def hullTest (φ : Formula 2) : Formula 4 :=
  (lower hullFactsDef id Empty.elim).conjunction (rename φ.restrictTo ![1,2,0])

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem hullTest_read (φ : Formula 2) (T C γ θ : V) (hc : C ∈ T) (hg : γ ∈ T) :
    (hullTest φ).eval (· ∈ ·) ![T,C,γ,θ] ↔ hullFactsDef.Evalb ![T,C,γ,θ] ∧
      φ.eval (domainMem T) (![⟨C,hc⟩,⟨γ,hg⟩] : Fin 2 → Domain (fun x y : V => x ∈ y) T) := by
  let vals : Fin 2 → Domain (fun x y : V => x ∈ y) T := ![⟨C,hc⟩,⟨γ,hg⟩]
  have eq : (![T,C,γ,θ] : Fin 4 → V) ∘ (![1,2,0] : Fin 3 → Fin 4) = Fin.snoc (fun i => (vals i).val) T := by
    funext i; fin_cases i <;> rfl
  rw [hullTest,Formula.eval_conjunction,rename_eval,eq]
  exact and_congr (quoted _ _) (φ.eval_restrictTo (· ∈ ·) T vals)

def belowDef : SetTheorySemisentence 3 :=
  “C γ θ. ∃ W, !sUnion.dfn W C ∧ ∃ α ∈ θ, !IsOrdinal.dfn α ∧ ∃ S, !relativeConstructibleStageDef S C α ∧
    W ∈ S ∧ C ∈ S ∧ γ ∈ S ∧ ∃ r ∈ S, ¬!solvesTableDef W C γ r”

private theorem below_eval (C γ θ : V) : belowDef.Evalb ![C,γ,θ] ↔
    ∃ α : Ordinal V, α.val ∈ θ ∧
      let S := relativeConstructibleStage C α.val
      ⋃ˢ C ∈ S ∧ C ∈ S ∧ γ ∈ S ∧ ∃ r ∈ S, ¬SolvesTable (⋃ˢ C) C γ r := by
  simp [belowDef,sUnion.defined.iff,IsOrdinal.defined.iff,relativeConstructibleStage_defines.iff,solvesTable_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,-Subtype.exists]
  exact ⟨fun ⟨a,ha,ord,rest⟩ => ⟨ord.toOrdinal,ha,rest⟩,fun ⟨a,ha,rest⟩ => ⟨a.val,ha,a.ordinal,rest⟩⟩

/-- A metatheoretic consequence of full ZF hulls can be applied
below Θ using only finite elementary reflection in the original L(X). -/
theorem pointed_hull_consequence {X : V} (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (naturals : (ω : V) ⊆ cumulativeLevel height.val) (carrier : X = cumulativeLevel height.succ.val)
    (φ : Formula 2) (goal : SetTheorySemisentence 3)
    (derive : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (T : M) [Nonempty (Domain (fun a b : M => a ∈ b) T)] [(Domain (fun a b : M => a ∈ b) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      IsTransitive T → (ω : M) ∈ T → ∀ (c g : Domain (fun a b : M => a ∈ b) T) (θ : M),
        IsTransitive c.val → (∀ a ∈ T, IsOrdinal a → a ∈ θ) → φ.eval (domainMem T) ![c,g] → goal.Evalb ![c.val,g.val,θ]) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ γ θ : Point, γ.val ⊆ X → CarrierTheta C θ → φ.eval (· ∈ ·) ![C,γ] → goal.Evalb ![C,γ,θ] := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro γ θ sub least classTruth
  let v : Fin 3 → Point := ![C,γ,θ]
  have trX : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height.succ
  have tr : IsTransitive C := (TransitiveClass.transitive_iff C).mpr trX
  have omegaC : (ω : Point) ∈ C := by
    change (ω : Point).val ∈ X
    rw [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem),carrier,OpenTuring.SetTheory.Rank.level_succ]
    exact mem_power_iff.mpr naturals
  have finite (F : Finset {σ : SetTheorySentence // σ ∈ (𝗭𝗙 : SetTheory)}) :
      ∃ t : Point, ∃ live : IsNonempty t,
        letI : Nonempty (Domain (fun a b : Point => a ∈ b) t) := ⟨⟨live.nonempty.choose,live.nonempty.choose_spec⟩⟩
        (hullTest φ).eval (· ∈ ·) (Fin.cases t v) ∧ ∀ i ∈ F, (Domain (fun a b : Point => a ∈ b) t)↓[ℒₛₑₜ] ⊧ i.val := by
    obtain ⟨T,hc,hg,trans,bounded,truth,axioms⟩ := finite_pointed_hull height closed naturals carrier sub γ.property θ least φ
      classTruth F
    have facts := (hullFacts_eval T C γ θ).mpr ⟨trans,tr,hc,hg,trans.transitive C hc _ omegaC,
      fun a ha ord => bounded ord.toOrdinal ha⟩
    refine ⟨T,⟨C,hc⟩,?_,axioms⟩
    change (hullTest φ).eval (· ∈ ·) ![T,C,γ,θ]
    exact (hullTest_read φ T C γ θ hc hg).mpr ⟨facts,truth⟩
  obtain ⟨M,sets,inh,e,T,elementary,live,law,model⟩ := extend_with_zf_hull v (hullTest φ) finite
  letI : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ hσ => by
    have preserved := elementary (lower σ id Empty.elim) (![] : Fin 0 → Point)
    have empty : e ∘ (![] : Fin 0 → Point) = ![] := Subsingleton.elim _ _
    rw [empty] at preserved
    exact (closed_eval σ).mp (preserved.mp ((closed_eval σ).mpr (Theory.models Point 𝗭𝗙 hσ)))⟩
  letI : Nonempty (Domain (fun a b : M => a ∈ b) T) := ⟨⟨live.nonempty.choose,live.nonempty.choose_spec⟩⟩
  letI : (Domain (fun a b : M => a ∈ b) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model
  have env : Fin.cases T (e ∘ v) = (![T,e C,e γ,e θ] : Fin 4 → M) := by funext i; fin_cases i <;> rfl
  rw [env] at law
  have raw := (Formula.eval_conjunction _ _ _ _).mp law
  obtain ⟨tTrans,cTrans,hc,hg,omega,bounded⟩ := (hullFacts_eval _ _ _ _).mp ((quoted _ _).mp raw.1)
  have localTruth := ((hullTest_read φ _ _ _ _ hc hg).mp law).2
  let c : Domain (fun a b : M => a ∈ b) T := ⟨e C,hc⟩
  let g : Domain (fun a b : M => a ∈ b) T := ⟨e γ,hg⟩
  have below := derive M T tTrans omega c g (e θ) cTrans bounded localTruth
  have result := elementary (lower goal id Empty.elim) v
  have mapped : e ∘ v = ![e C,e γ,e θ] := by funext i; fin_cases i <;> rfl
  rw [mapped] at result
  exact (quoted goal v).mp (result.mpr ((quoted _ _).mpr below))

/-- Localization below the constructible Θ. The elementary extension is
used only to realize the finite hull types; the existential stage bound
is transferred back in the ordinary membership language. -/
theorem localize_bad_rule {X : V} (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (naturals : (ω : V) ⊆ cumulativeLevel height.val) (carrier : X = cumulativeLevel height.succ.val) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ (γ θ : Point), γ.val ⊆ X → CarrierTheta C θ → locatedBadDef.Evalb ![C,γ] → belowDef.Evalb ![C,γ,θ] := by
  letI := class_zf X
  dsimp only
  intro γ θ sub least existsBad
  refine pointed_hull_consequence height closed naturals carrier (lower locatedBadDef id Empty.elim) belowDef ?_ γ θ sub least
    ((quoted _ _).mpr existsBad)
  intro M inst inh zf T live full tr omega c g θ cTrans bounded truth
  have localEval := (quoted locatedBadDef ![c,g]).mp (show (lower locatedBadDef id Empty.elim).eval (· ∈ ·) ![c,g] from truth)
  exact (below_eval c.val g.val θ).mpr (locate_from_zf_hull tr omega c g cTrans θ bounded localEval)

/-- A failure in L(X) occurs in a stage below its actual Θ. The
offending rule in the smaller upper stage may differ from the initial
one, while the carrier and length are the original named sets. -/
theorem upper_bad_stage_below_theta {X : V} (height : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed height)
    (naturals : (ω : V) ⊆ cumulativeLevel height.val) (carrier : X = cumulativeLevel height.succ.val) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let C := basePoint X
    ∀ (γ θ r : Point), γ.val ⊆ X → CarrierTheta C θ → ¬SolvesTable (⋃ˢ C) C γ r →
      ∃ α : Ordinal Point, α.val ∈ θ ∧ StageHasBadRule (⋃ˢ C) C γ (relativeConstructibleStage C α.val) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro γ θ r subset least failure
  have trans : IsTransitive X := carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive height.succ
  let inside (p : Point) : ConstructiblePoint C :=
    ⟨p,(TransitiveClass.constructible_iff C trans (OpenTuring.SetTheory.Classes.ordinal_in_class X) p).mpr p.property⟩
  obtain ⟨α,holds⟩ := containing_parameters (![inside (⋃ˢ C),inside C,inside γ,inside r] : Fin 4 → ConstructiblePoint C)
  have present := (located_bad_eval C γ).mpr ⟨α,holds 0,holds 1,holds 2,r,holds 3,failure⟩
  obtain ⟨β,small,w,c,g,t,ht,bad⟩ := (below_eval C γ θ).mp
    (localize_bad_rule height closed naturals carrier γ θ subset least present)
  exact ⟨β,small,(stageHasBadRule_iff (stages_transitive C β) w c g).mpr ⟨t,ht,bad⟩⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
