module
public import OpenTuring.FirstOrder.InternalProof.CutReduction
public import OpenTuring.FirstOrder.InternalProof.Discharge

/-! # Cut elimination inside arbitrary PA models

The proof first lowers one internal degree bound, using actual cut reduction,
then applies full definable PA induction to that bound. No standardness of a
proof code, its formula complexity, or its derivation height is assumed.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem lower_degree_proof {bound d : V}
    (proof : Ranked (∅ : Theory L) (bound+1) d) :
    DerivableBelow (∅ : Theory L) bound (fstIdx d) := by
  let := ranked_defined (T := (∅ : Theory L)) (V := V)
  let := derivableBelow_defined (T := (∅ : Theory L)) (V := V)
  have predicate : ℒₒᵣ-predicate (fun d : V =>
      Ranked (∅ : Theory L) (bound+1) d → DerivableBelow (∅ : Theory L) bound (fstIdx d)) := by
    definability
  apply OpenTuring.ArithmeticModel.order_induction predicate ?_ d proof
  intro d ih proof
  have permitted := Restricted.allowed proof
  rcases Restricted.rule proof with ⟨valid,
    (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hp⟩ | ⟨s,p,q,dp,dq,rfl,hp,hdp,hdq⟩ |
    ⟨s,p,q,d,rfl,hp,hd⟩ | ⟨s,p,d,rfl,hp,hd⟩ | ⟨s,p,t,d,rfl,hp,ht,hd⟩ |
    ⟨s,d,rfl,sub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,p,rfl,hp,mem⟩)⟩
  · simp only [fstIdx_axL] at valid ⊢
    exact DerivableBelow.em valid hp hn
  · simp only [fstIdx_verumIntro] at valid ⊢
    exact DerivableBelow.verum valid hp
  · simp only [fstIdx_andIntro] at valid ⊢
    apply DerivableBelow.conjunction valid hp
    · simpa only [hdp.1] using ih dp (by simp) hdp.2
    · simpa only [hdq.1] using ih dq (by simp) hdq.2
  · simp only [fstIdx_orIntro] at valid ⊢
    apply DerivableBelow.disjunction valid hp
    simpa only [hd.1] using ih d (by simp) hd.2
  · simp only [fstIdx_allIntro] at valid ⊢
    apply DerivableBelow.universal valid hp
    simpa only [hd.1] using ih d (by simp) hd.2
  · simp only [fstIdx_exsIntro] at valid ⊢
    apply DerivableBelow.existential valid hp ht
    simpa only [hd.1] using ih d (by simp) hd.2
  · simp only [fstIdx_wkRule] at valid ⊢
    exact DerivableBelow.weaken valid sub (ih d (by simp) hd)
  · simp only [fstIdx_shiftRule] at valid ⊢
    simpa only [eq] using (ih d (by simp) hd).shift
  · simp only [fstIdx_cutRule] at valid ⊢
    apply DerivableBelow.cut_admissible
      (le_iff_lt_succ.mpr ((CutAllowed.cut _ _ _ _ _).mp permitted))
    · simpa only [h₁.1] using ih d₁ (by simp) h₁.2
    · simpa only [h₂.1] using ih d₂ (by simp) h₂.2
  · have impossible : False := by
      change V ⊧/![p] (⊥ : Semisentence ℒₒᵣ 1) at mem
      simpa using mem
    exact impossible.elim

theorem DerivableBelow.lower_degree {bound s : V}
    (proof : DerivableBelow (∅ : Theory L) (bound+1) s) :
    DerivableBelow (∅ : Theory L) bound s := by
  obtain ⟨d,rfl,proof⟩ := proof
  exact lower_degree_proof proof

/-- Eliminate every cut below any internal bound, including a nonstandard one. -/
theorem DerivableBelow.eliminate_cuts {bound s : V}
    (proof : DerivableBelow (∅ : Theory L) bound s) :
    DerivableBelow (∅ : Theory L) 0 s := by
  let := derivableBelow_defined (T := (∅ : Theory L)) (V := V)
  have predicate : ℒₒᵣ-predicate (fun bound : V => ∀ s,
      DerivableBelow (∅ : Theory L) bound s → DerivableBelow (∅ : Theory L) 0 s) := by
    definability
  apply OpenTuring.ArithmeticModel.induction predicate ?_ ?_ bound s proof
  · intro s proof
    exact proof
  · intro bound ih s proof
    exact ih s proof.lower_degree

/-- Every actual internal logical derivation admits an actual internal
cut-free derivation of the same sequent. -/
theorem cut_elimination {s : V} (proof : Derivable (∅ : Theory L) s) :
    DerivableBelow (∅ : Theory L) 0 s := by
  obtain ⟨d,seq,derivation⟩ := proof
  obtain ⟨bound,ranked⟩ := Ranked.exists_bound derivation
  exact (show DerivableBelow (∅ : Theory L) bound s from ⟨d,seq,ranked⟩).eliminate_cuts

theorem cut_elimination_proof {d : V} (proof : Derivation (∅ : Theory L) d) :
    ∃ normalized, fstIdx normalized = fstIdx d ∧ CutFree (∅ : Theory L) normalized :=
  cut_elimination ⟨d,rfl,proof⟩

theorem cut_free_iff_derivable {s : V} :
    DerivableBelow (∅ : Theory L) 0 s ↔ Derivable (∅ : Theory L) s :=
  ⟨DerivableBelow.derivable,cut_elimination⟩

/-- Discharge a closed finite theory context and normalize its actual internal
refutation. This is the endpoint consumed by internal Herbrand extraction. -/
theorem discharge_and_normalize {T : Theory L} [T.Δ₁] {context : V}
    (formed : IsFormulaSet L context) (closed : setShift L context = context)
    (axioms : ∀ p ∈ T.Δ₁Class (V := V), neg L p ∈ context)
    (proof : Provable T (^⊥ : V)) : DerivableBelow (∅ : Theory L) 0 context :=
  cut_elimination (discharge_refutation formed closed axioms proof)

end OpenTuring.FirstOrder.InternalProof
