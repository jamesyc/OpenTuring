module

public import OpenTuring.Theory.ZF.ORear.WitnessHulls
public import OpenTuring.Theory.ZF.ORear.ToZF.Decode
public import OpenTuring.SetTheory.Hulls.Witness

/-! Soundness of the signed Hilbert calculus in the cumulative hierarchy.

External choice and countable union construct a witness hull for every
binary relation on `ZFSet.{0}`. This validates the gated axiom even when
its source and target variable labels coincide.
-/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named

private abbrev Z := ZFSet.{0}
private abbrev E (x y : Z) := x ∈ y
private def Val (s : Nat → Z) (c : Nat) : Prop := Holds E s (cgbDec c)

private theorem val_imp (s : Nat → Z) (a b : Nat) : Val s (cI a b) ↔ (Val s a → Val s b) := by
  simp only [Val, cgbDec_cI, Holds]
private theorem val_all (s : Nat → Z) (i a : Nat) : Val s (cQ i a) ↔ ∀ v, Val (Function.update s i v) a := by
  simp only [Val, cgbDec_cQ, Holds]
private theorem val_neg_mem (s : Nat → Z) (a b : Nat) : Val s (cM a b) ↔ s b ∉ s a := by
  simp only [Val, cgbDec_cM, Holds, E]
private theorem val_neg_eq (s : Nat → Z) (a b : Nat) : Val s (cE a b) ↔ s a ≠ s b := by
  simp only [Val, cgbDec_cE, Holds]
private theorem val_false (s : Nat → Z) : Val s cF ↔ False := by simp only [Val, cgbDec_cF, Holds]

private theorem unused (s : Nat → Z) (a : Nat) (b : Z) : Val (Function.update s a b) a ↔ Val s a :=
  holds_unused E s b (FOFormula.usesVar_of_ge_freshVar _ (cgbDec_freshVar a))

/-- The formula coded by `a` supplies a binary relation when its source and
target labels are assigned values. These labels may coincide. -/
private def Rel (s : Nat → Z) (a d h : Nat) (u v : Z) : Prop :=
  Val (Function.update (Function.update s d u) h v) a
private def Scope (s t : Nat → Z) (a d h : Nat) : Prop :=
  ∀ i, i ≠ a → i ≠ d → i ≠ h → t i = s i

private theorem scope_update {s t : Nat → Z} {a d h i : Nat} (hs : Scope s t a d h)
    (hi : i = a ∨ i = d ∨ i = h) (v : Z) : Scope s (Function.update t i v) a d h := by
  intro j ja jd jh
  have hh : j ≠ i := by rcases hi with rfl | rfl | rfl <;> assumption
  rw [Function.update_of_ne hh]
  exact hs j ja jd jh

private theorem matrix {s t : Nat → Z} {a d h : Nat} (hs : Scope s t a d h) :
    Val t a ↔ Rel s a d h (t d) (t h) := by
  let r := Function.update (Function.update s d (t d)) h (t h)
  have eqn : t = Function.update r a (t a) := by
    funext i
    by_cases ia : i = a
    · simp [ia]
    by_cases ih : i = h
    · simp [r, ih, Ne.symm (show a ≠ h by grind)]
    by_cases id : i = d
    · simp [r, id, show d ≠ a by grind, show d ≠ h by grind]
    simp [r, ia, ih, id, hs i ia id ih]
  exact (Iff.of_eq (congrArg (fun x => Val x a) eqn)).trans (unused r a (t a))

private theorem matrix_at_target {s t : Nat → Z} {a d h : Nat} (hs : Scope s t a d h) (v : Z) :
    Val (Function.update t h v) a ↔ Rel s a d h (t d) v := by
  rw [matrix (scope_update hs (Or.inr (Or.inr rfl)) v), Function.update_self]
  by_cases dh : d = h
  · simp [Rel, dh, Function.update_idem]
  · simp [Function.update_of_ne dh]

private theorem val_coverage {s t : Nat → Z} {a d h : Nat} (hs : Scope s t a d h) (ha : a ≠ h) :
    Val t (cHB a h) ↔ Covered E (Rel s a d h) (t a) (t d) := by
  simp only [cHB, val_all, val_imp, val_neg_mem, val_false, Function.update_idem, matrix_at_target hs, Function.update_self,
    Function.update_of_ne ha]
  unfold Covered E
  grind

private theorem val_subset (s : Nat → Z) {a d h : Nat} (had : a ≠ d) (hah : a ≠ h) :
    Val s (cSubQ a d h) ↔ s d ⊆ s h := by
  simp only [cSubQ, val_all, val_imp, val_neg_mem, Function.update_self, Function.update_of_ne (Ne.symm had),
    Function.update_of_ne (Ne.symm hah)]
  change (∀ v : Z, (v ∉ s h) → (v ∉ s d)) ↔ ∀ v ∈ s d, v ∈ s h
  grind

private theorem membership_vacuity (s : Nat → Z) {a d h : Nat} (had : a ≠ d) (hah : a ≠ h) :
    Val s (cVMQ a d h) := by
  simp [cVMQ, val_imp, val_all, val_neg_mem, Function.update_of_ne had.symm, Function.update_of_ne hah.symm]
private theorem membership_congruence (s : Nat → Z) {a d h : Nat} (had : a ≠ d) (hah : a ≠ h) :
    Val s (cA34Q a d h) := by
  simp only [cA34Q, val_imp, val_all, val_neg_mem, val_neg_eq, val_false, Function.update_self, Function.update_of_ne had.symm, Function.update_of_ne hah.symm]
  intro t eqn
  simp [eqn] at t

private theorem gate_valid {s : Nat → Z} {a d h : Nat} (had : a ≠ d) (hah : a ≠ h)
    (existence : ∃ C, WitnessHull E (Rel s a d h) (s d) C) : Val s (cAxG a d h) := by
  obtain ⟨C, start, closed⟩ := existence
  let t := Function.update s a C
  have ctx : Scope s t a d h := scope_update (by intro i _ _ _; rfl) (Or.inl rfl) C
  have cAt : t a = C := Function.update_self ..
  have dAt : t d = s d := Function.update_of_ne had.symm ..
  simp only [cAxG, val_imp, val_false]
  intro denied
  have never := denied (membership_vacuity s had hah) (membership_congruence s had hah)
  simp only [cCoreQ, val_all, val_imp, val_false] at never
  apply never C ((val_coverage ctx hah).mpr (by simpa only [cAt, dAt] using start))
  simp only [cHP, val_all, val_imp, val_neg_mem]
  intro z noSub member
  have hz : z ∈ C := by simpa only [Function.update_self, Function.update_of_ne hah, cAt] using member
  obtain ⟨⟨p, hp⟩, bound⟩ := closed z hz
  let tz := Function.update t h z
  have cz : Scope s tz a d h := scope_update ctx (Or.inr (Or.inr rfl)) z
  have zAt : tz h = z := Function.update_self ..
  have ca : tz a = C := by simp [tz, Function.update_of_ne hah, cAt]
  change Val tz (cHS a d h) at noSub
  simp only [cHS, val_all, val_imp, val_false, Function.update_idem] at noSub
  by_cases dh : d = h
  · subst h
    have ignore (u u' v : Z) : Rel s a d d u v ↔ Rel s a d d u' v := by
      simp only [Rel, Function.update_idem]
    apply noSub z
    · rw [matrix_at_target cz z]
      exact (ignore _ _ _).mp hp
    · intro u _
      apply (val_coverage (scope_update cz (Or.inr (Or.inl rfl)) u) hah).mpr
      simp only [Function.update_self, Function.update_of_ne hah, ca]
      unfold Covered at start ⊢
      exact fun ⟨v, hv⟩ => by
        obtain ⟨w, hw, kw⟩ := start ⟨v,(ignore _ _ _).mp hv⟩
        exact ⟨w, hw,(ignore _ _ _).mp kw⟩
  · apply noSub p
    · rw [matrix (scope_update cz (Or.inr (Or.inl rfl)) p), Function.update_self, Function.update_of_ne (Ne.symm dh), zAt]
      exact hp
    · intro u subset
      have hu := (val_subset _ had hah).mp subset
      rw [Function.update_self, Function.update_of_ne (Ne.symm dh), zAt] at hu
      apply (val_coverage (scope_update cz (Or.inr (Or.inl rfl)) u) hah).mpr
      rw [Function.update_self, Function.update_of_ne had, ca]
      exact bound u hu

/-- A witness hull for each decoded relation validates all raw Hilbert
axioms and both proof rules under every variable assignment. -/
theorem rules_sound
    (hull : ∀ (R : ZFSet.{0} → ZFSet.{0} → Prop) (u : ZFSet.{0}), ∃ C, WitnessHull (fun x y : ZFSet.{0} => x ∈ y) R u C)
    {n : Nat} (deriv : CGB2Proof n) (s : Nat → ZFSet.{0}) : Holds (fun x y : ZFSet.{0} => x ∈ y) s (cgbDec n) := by
  change Val s n
  induction deriv generalizing s with
  | ax0 => simp [Val, cgbDec_zero, Holds]
  | axA16 a d h =>
    simp only [cAxA16, val_imp, val_all, val_false, Function.update_idem]
    intro H ex
    by_contra bad
    apply ex
    intro v
    exact H v (fun all => bad (by simpa only [Function.update_eq_self] using all (s h)))
  | axA5' a d h =>
    simp only [cAxA5', val_imp, val_all]
    intro H u v
    by_cases ad : a = d
    · subst d; simpa only [Function.update_idem] using H v v
    · rw [Function.update_comm ad]
      exact H v u
  | axA2 d h =>
    simp only [cAxA2, val_imp, val_false, val_all, val_neg_eq, Function.update_self]
    intro neg
    exact neg (s d) (by by_cases dh : d = h <;> simp [dh])
  | axA7 a d h u _ => simp only [cAxA7, val_imp]; grind
  | axG a d h ad ah => exact gate_valid ad ah (hull _ _)
  | mp _ _ hi ha => exact (val_imp _ _ _).mp (hi s) (ha s)
  | gen d _ ih => exact (val_all _ _ _).mpr fun v => ih (Function.update s d v)

export OpenTuring.SetTheory.Hulls (witnessHullFor)

/-- The countable union of successive witness sets contains the required
seed witnesses and covers the subsets of every hull member. -/
theorem witnessHull (R : ZFSet.{0} → ZFSet.{0} → Prop) (seed : ZFSet.{0}) :
    ∃ C, WitnessHull (fun x y : ZFSet.{0} => x ∈ y) R seed C := by
  obtain ⟨C, first, step⟩ := witnessHullFor ZFSet.powerset R seed
  refine ⟨C, first, fun z hz => ⟨(step z hz).1, fun x hx => ?_⟩⟩
  exact (step z hz).2 x (ZFSet.mem_powerset.mpr fun _ h => hx _ h)

/-- Every raw derivation is true in the standard cumulative hierarchy,
including derivations whose gated source and target labels coincide. -/
theorem standard_sound {n : Nat} (deriv : CGB2Proof n) (s : Nat → ZFSet.{0}) :
    Holds (fun x y : ZFSet.{0} => x ∈ y) s (cgbDec n) :=
  rules_sound witnessHull deriv s

/-- The decoded refutation code is false in the cumulative hierarchy. -/
theorem not_cgb2Inconsistent : ¬ CGB2Inconsistent := by
  intro h
  have contradiction := standard_sound h (fun _ => ∅)
  simp only [cgbDec_one, Holds] at contradiction

end OpenTuring.Theory.ZF.ORear
