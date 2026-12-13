/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Named.HilbertDerivation

/-! Quantifier, equality and gated Hilbert rules. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Named

open OpenTuring.Encoding.Pairing

/-! ### 4.1 Quantifier basics from `A16`, `A5'`, `A2` -/

theorem gb2_cAxA16 (a d h : Nat) :
    CGB2Proof (cI (cQ d (cI (cI (cQ d a) cF) h)) (cI (cI (cQ d h) cF) a)) :=
  CGB2Proof.axA16 a h d

theorem gb2_cAxA6 (d h : Nat) : CGB2Proof (cI (cI (cQ d (cI (cQ d h) cF)) cF) h) :=
  CGB2Proof.mp (gb2_cAxA16 h d (cI (cQ d h) cF)) (CGB2Proof.gen d (gb2_cId (cI (cQ d h) cF)))

theorem gb2_cRM (d X Y : Nat) (hXY : CGB2Proof (cI X Y)) : CGB2Proof (cI (cQ d X) (cQ d Y)) := by
  let arg := cI (cQ d X) cF
  have hst1 : CGB2Proof (cI (cI (cQ d arg) cF) Y) := gb2_cComp (gb2_cAxA6 d X) hXY
  have hcontra : CGB2Proof (cI (cI (cQ d Y) cF) arg) :=
    CGB2Proof.mp (gb2_cAxA16 arg d Y) (CGB2Proof.gen d hst1)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cQ d Y)))
    (cGB2ProvL_imp_intro ?_))
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hcontra) (cGB2ProvL_head _ _))
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

theorem gb2_cAxA1 (a d h : Nat) : CGB2Proof (cI (cQ d a) (cI (cQ d (cI a h)) (cQ d h))) := by
  let arg := cI (cQ d a) (cI (cQ d (cI a h)) cF)
  have ht1 : CGB2Proof (cI (cI a cF) (cQ d (cI (cQ d a) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 d a)) (cGB2ProvL_head _ _))
  have hrm1 : CGB2Proof (cI (cQ d (cI (cQ d a) cF)) (cQ d arg)) := by
    refine gb2_cRM d (cI (cQ d a) cF) arg ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (a := cQ d a) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hbr1 : CGB2Proof (cI (cI a cF) (cQ d arg)) := gb2_cComp ht1 hrm1
  have ht3 : CGB2Proof (cI (cI (cI a h) cF) (cQ d (cI (cQ d (cI a h)) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 d (cI a h))) (cGB2ProvL_head _ _))
  have hrm2 : CGB2Proof (cI (cQ d (cI (cQ d (cI a h)) cF)) (cQ d arg)) :=
    gb2_cRM d (cI (cQ d (cI a h)) cF) arg (gb2_cK (cI (cQ d (cI a h)) cF) (cQ d a))
  have hbr2 : CGB2Proof (cI (cI (cI a h) cF) (cQ d arg)) := gb2_cComp ht3 hrm2
  have hant : CGB2Proof (cI (cI (cQ d arg) cF) h) := by
    refine @cGB2ProvL_imp_intro [] _ _ ?_
    have ha : cGB2ProvL [cI (cQ d arg) cF] a :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
        (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
          (cGB2ProvL_mp (cGB2ProvL_of_proof hbr1) (cGB2ProvL_head _ _))))
    have hah : cGB2ProvL [cI (cQ d arg) cF] (cI a h) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cI a h)))
        (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
          (cGB2ProvL_mp (cGB2ProvL_of_proof hbr2) (cGB2ProvL_head _ _))))
    exact cGB2ProvL_mp hah ha
  have hr0 : CGB2Proof (cI (cI (cQ d h) cF) arg) :=
    CGB2Proof.mp (gb2_cAxA16 arg d h) (CGB2Proof.gen d hant)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof
    (gb2_cDne (cQ d h)))
    (cGB2ProvL_imp_intro ?_)))
  exact cGB2ProvL_mp
    (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hr0) (cGB2ProvL_head _ _))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

theorem cGB2ProvL_gen_list (d : Nat) {L : List Nat} {φ : Nat} (h : cGB2ProvL L φ) :
    cGB2ProvL (L.map (cQ d)) (cQ d φ) := by
  induction L generalizing φ with
  | nil => exact CGB2Proof.gen d h
  | cons a _ ih =>
    have h1 := ih (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_imp_elim
      (cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.mp (gb2_cSwap (cQ d a) (cQ d (cI a φ)) (cQ d φ))
        (gb2_cAxA1 a d φ))) h1)

/-- Discharge a `cQ v`-mapped context whose members are all vacuous in `v`. -/
theorem cGB2ProvL_discharge (v : Nat) : ∀ (L : List Nat) (ψ : Nat),
    (∀ c ∈ L, CGB2Proof (cI c (cQ v c))) → cGB2ProvL (L.map (cQ v)) ψ → cGB2ProvL L ψ
  | [], _, _, h => h
  | a :: L, ψ, hL, h => by
    have h1 : cGB2ProvL L (cI (cQ v a) ψ) :=
      cGB2ProvL_discharge v L _ (fun c hc => hL c (List.Mem.tail _ hc)) (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_mp (cGB2ProvL_tail h1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof (hL a (List.Mem.head _))) (cGB2ProvL_head a L))

/-- Generalization over a context that is vacuous in the generalized variable. -/
theorem cGB2ProvL_gen_vac (v : Nat) {L : List Nat} {φ : Nat}
    (hL : ∀ c ∈ L, CGB2Proof (cI c (cQ v c))) (h : cGB2ProvL L φ) : cGB2ProvL L (cQ v φ) :=
  cGB2ProvL_discharge v L _ hL (cGB2ProvL_gen_list v h)

theorem gb2_cDomainD (x : Nat) : CGB2Proof (cI (cQ x cF) cF) :=
  gb2_cComp (gb2_cRM x cF (cE 0 x) (gb2_cExFalso (cE 0 x))) (CGB2Proof.axA2 0 x)

/-! ### 4.2 Conjunction combinators (`cAnd a b := ¬(a → ¬b)`) -/

def cAnd (a b : Nat) : Nat := cI (cI a (cI b cF)) cF
def cIff (a b : Nat) : Nat := cAnd (cI a b) (cI b a)

theorem gb2_cAnd_intro {L : List Nat} {a b : Nat}
    (ha : cGB2ProvL L a) (hb : cGB2ProvL L b) : cGB2ProvL L (cAnd a b) :=
  cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_head _ _) (cGB2ProvL_tail ha))
    (cGB2ProvL_tail hb))

theorem gb2_cAnd_left {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cAnd a b)) : cGB2ProvL L a :=
  cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
    (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_tail h)
      (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cExFalso (cI b cF)))
        (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) (cGB2ProvL_head _ _))))))

theorem gb2_cAnd_right {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cAnd a b)) : cGB2ProvL L b :=
  cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne b))
    (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_tail h)
      (cGB2ProvL_imp_intro (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))))

theorem gb2_cAnd_elimL (a b : Nat) : CGB2Proof (cI (cAnd a b) a) :=
  @cGB2ProvL_imp_intro [] (cAnd a b) a (gb2_cAnd_left (b := b) (cGB2ProvL_head (cAnd a b) []))

theorem gb2_cAnd_elimR (a b : Nat) : CGB2Proof (cI (cAnd a b) b) :=
  @cGB2ProvL_imp_intro [] (cAnd a b) b (gb2_cAnd_right (a := a) (cGB2ProvL_head (cAnd a b) []))

/-! ### 4.3 Extraction of `VM`, `A34Q`, and `¬Core` from the gated `G` -/

theorem gb2_cVM (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cM d h) (cQ a (cM d h))) := by
  let VM := cVMQ a d h
  let R := cI (cA34Q a d h) (cCoreQ a d h)
  have hG : CGB2Proof (cI (cI VM R) cF) := CGB2Proof.axG a d h had hah
  have h1 : CGB2Proof (cI (cI VM cF) (cI VM R)) := CGB2Proof.mp (gb2_cB' VM cF R) (gb2_cExFalso R)
  exact CGB2Proof.mp (gb2_cDne VM) (gb2_cComp h1 hG)

theorem gb2_cA34Q (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : CGB2Proof (cA34Q a d h) := by
  let VM := cVMQ a d h
  let A := cA34Q a d h
  let H := cCoreQ a d h
  have hG : CGB2Proof (cI (cI VM (cI A H)) cF) := CGB2Proof.axG a d h had hah
  have h1 : CGB2Proof (cI (cI A cF) (cI VM (cI A H))) :=
    gb2_cComp (CGB2Proof.mp (gb2_cB' A cF H) (gb2_cExFalso H)) (gb2_cK (cI A H) VM)
  exact CGB2Proof.mp (gb2_cDne A) (gb2_cComp h1 hG)

theorem gb2_cHull (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cCoreQ a d h) cF) := by
  let VM := cVMQ a d h
  let A := cA34Q a d h
  let H := cCoreQ a d h
  have hG : CGB2Proof (cI (cI VM (cI A H)) cF) := CGB2Proof.axG a d h had hah
  have h1 : CGB2Proof (cI H (cI VM (cI A H))) := gb2_cComp (gb2_cK H A) (gb2_cK (cI A H) VM)
  exact gb2_cComp h1 hG

/-! ### 4.4 Vacuous quantification for pure-`{M'}` codes -/

theorem gb2_cImp_vacQuant (v a b : Nat)
    (ha : CGB2Proof (cI a (cQ v a))) (hb : CGB2Proof (cI b (cQ v b))) :
    CGB2Proof (cI (cI a b) (cQ v (cI a b))) := by
  have hb_to : CGB2Proof (cI b (cQ v (cI a b))) :=
    gb2_cComp hb (gb2_cRM v b (cI a b) (gb2_cK b a))
  have hna_to : CGB2Proof (cI (cI a cF) (cQ v (cI a b))) := by
    have h1 := gb2_cComp (CGB2Proof.mp (gb2_cB _ a cF) (gb2_cAxA6 v a))
      (gb2_cDne (cQ v (cI (cQ v a) cF)))
    have h2 := gb2_cComp (CGB2Proof.mp (gb2_cB a (cQ v a) cF) ha)
      (CGB2Proof.mp (gb2_cB' a cF b) (gb2_cExFalso b))
    exact gb2_cComp h1 (gb2_cRM v (cI (cQ v a) cF) (cI a b) h2)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cQ v (cI a b))))
    (cGB2ProvL_imp_intro ?_))
  have hnb : cGB2ProvL [cI (cQ v (cI a b)) cF, cI a b] (cI b cF) :=
    cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hb_to) (cGB2ProvL_head b _)))
  have ha' : cGB2ProvL [cI (cQ v (cI a b)) cF, cI a b] a :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
      (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hna_to) (cGB2ProvL_head _ _))))
  exact cGB2ProvL_mp hnb (cGB2ProvL_mp (a := a) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    ha')

theorem gb2_cVacQuant (v : Nat) :
    ∀ φ : Nat, cPureMem φ = true → cUsesVar v φ = false → CGB2Proof (cI φ (cQ v φ)) := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc hp _
    rcases cPureMem_lt4 hc hp with rfl | rfl
    · exact CGB2Proof.mp (gb2_cK (cQ v 0) 0) (CGB2Proof.gen v CGB2Proof.ax0)
    · exact gb2_cExFalso _
  · intro a b iha ihb hp hv
    rw [cPureMem_cI, Bool.and_eq_true] at hp
    rw [cUsesVar_cI, Bool.or_eq_false_iff] at hv
    exact gb2_cImp_vacQuant v a b (iha hp.1 hv.1) (ihb hp.2 hv.2)
  · intro z a iha hp hv
    rw [cPureMem_cQ] at hp
    rw [cUsesVar_cQ, Bool.or_eq_false_iff] at hv
    exact gb2_cComp (gb2_cRM z a (cQ v a) (iha hp hv.2)) (CGB2Proof.axA5' v z a)
  · intro a b _ hv
    rw [cUsesVar_cM, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at hv
    exact gb2_cVM v a b hv.1 hv.2
  · intro a b hp; rw [cPureMem_cE] at hp; cases hp

theorem gb2_cVacQuant_neg (v ψ : Nat) (hp : cPureMem ψ = true) (hv : cUsesVar v ψ = false) :
    CGB2Proof (cI (cI ψ cF) (cQ v (cI ψ cF))) :=
  gb2_cImp_vacQuant v ψ cF (gb2_cVacQuant v ψ hp hv) (gb2_cExFalso (cQ v cF))

/-! ### 4.5 Self-instantiation `T : ∀x.ψ → ψ` for pure-`{M'}` codes (via the `G` hull) -/

private theorem gb2_cT_aux (x ψ φ : Nat) (hpφ : cPureMem φ = true) (hx : φ ≠ x)
    (h1 : CGB2Proof (cI ψ (cI φ cF))) (h2 : CGB2Proof (cI (cI ψ cF) φ)) :
    CGB2Proof (cI (cQ x ψ) ψ) := by
  let bin := cQ x (cI φ (cM φ x))
  let X := cI φ (cI bin cF)
  let B := cQ x X
  let P := cHP φ (φ + 1) x
  have s1 : CGB2Proof (cI (cQ x (cI φ cF)) bin) :=
    gb2_cRM x (cI φ cF) (cI φ (cM φ x)) (CGB2Proof.mp
      (gb2_cB' φ cF (cM φ x)) (gb2_cExFalso (cM φ x)))
  have s2 : cGB2ProvL [φ, cQ x (cI φ cF)] (cI X cF) := by
    refine cGB2ProvL_imp_intro ?_
    have hnb : cGB2ProvL [X, φ, cQ x (cI φ cF)] (cI bin cF) :=
      cGB2ProvL_mp (cGB2ProvL_head _ _) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    have hb : cGB2ProvL [X, φ, cQ x (cI φ cF)] bin :=
      cGB2ProvL_mp (cGB2ProvL_of_proof s1) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _))))
    exact cGB2ProvL_mp hnb hb
  have s3 : CGB2Proof (cI (cI X cF) (cQ x (cI B cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 x X)) (cGB2ProvL_head _ _))
  have s34 : CGB2Proof (cI (cI X cF) (cQ x (cI B (cI P cF)))) :=
    gb2_cComp s3 (gb2_cRM x (cI B cF) (cI B (cI P cF)) (CGB2Proof.mp
      (gb2_cB' B cF (cI P cF)) (gb2_cExFalso _)))
  have s14 : cGB2ProvL [φ, cQ x (cI φ cF)] (cQ x (cI B (cI P cF))) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof s34) s2
  have hvac : ∀ c ∈ [φ, cQ x (cI φ cF)], CGB2Proof (cI c (cQ φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact gb2_cVacQuant c c hpφ (cUsesVar_of_le (Nat.le_refl c))
    · refine gb2_cVacQuant φ _ ?_ ?_
      · rw [cPureMem_cQ, cPureMem_cI, hpφ, cPureMem_cF]; rfl
      · rw [cUsesVar_cQ, cUsesVar_cI, cUsesVar_of_le (Nat.le_refl φ), cUsesVar_cF,
          natEq_false_of_ne hx]
        rfl
  have s15 : cGB2ProvL [φ, cQ x (cI φ cF)] (cQ φ (cQ x (cI B (cI P cF)))) :=
    cGB2ProvL_gen_vac φ hvac s14
  have s16 : cGB2ProvL [φ, cQ x (cI φ cF)] (cQ x (cCoreQ φ (φ + 1) x)) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.axA5' x φ (cI B (cI P cF)))) s15
  have hG : CGB2Proof (cQ x (cI (cCoreQ φ (φ + 1) x) cF)) :=
    CGB2Proof.gen x (gb2_cHull φ (φ + 1) x (by omega) hx)
  have hQF : cGB2ProvL [φ, cQ x (cI φ cF)] (cQ x cF) :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 _ x cF)) s16) (cGB2ProvL_of_proof hG)
  have hF : cGB2ProvL [φ, cQ x (cI φ cF)] cF :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDomainD x)) hQF
  have hF' : CGB2Proof (cI (cQ x (cI φ cF)) (cI φ cF)) :=
    cGB2ProvL_imp_intro (cGB2ProvL_imp_intro hF)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne ψ))
    (cGB2ProvL_imp_intro ?_))
  have hqn : cGB2ProvL [cI ψ cF, cQ x ψ] (cQ x (cI φ cF)) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cRM x ψ (cI φ cF) h1)) (cGB2ProvL_mem (List.Mem.tail _
      (List.Mem.head _)))
  have ha : cGB2ProvL [cI ψ cF, cQ x ψ] φ :=
    cGB2ProvL_mp (cGB2ProvL_of_proof h2) (cGB2ProvL_head _ _)
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hF') hqn) ha

/-- Self-instantiation `∀x.ψ → ψ` for every pure-`{M'}` code `ψ`. -/
theorem gb2_cT (x ψ : Nat) (hp : cPureMem ψ = true) : CGB2Proof (cI (cQ x ψ) ψ) := by
  have hpn : cPureMem (cI ψ cF) = true := by rw [cPureMem_cI, hp, cPureMem_cF]; rfl
  if hx : cI ψ cF = x then
    have hp3 : cPureMem (cI (cI (cI ψ cF) cF) cF) = true := by
      rw [cPureMem_cI, cPureMem_cI, hpn, cPureMem_cF]; rfl
    have hne : cI (cI (cI ψ cF) cF) cF ≠ x := by
      have := left_lt_cI (cI (cI ψ cF) cF) cF; have := left_lt_cI (cI ψ cF) cF; omega
    exact gb2_cT_aux x ψ _ hp3 hne (gb2_cComp (gb2_cDni ψ) (gb2_cDni (cI (cI ψ cF) cF)))
      (gb2_cDni (cI ψ cF))
  else
    exact gb2_cT_aux x ψ (cI ψ cF) hpn hx (gb2_cDni ψ) (gb2_cId _)

/-! ### 4.6 Gated atomic transports from `A34Q` -/

/-- `¬E(d,h) → (M'(a,h) → M'(a,d))` for `a ∉ {d, h}`. -/
theorem gb2_cA3f (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE d h) cF) (cI (cM a h) (cM a d))) := by
  let Sub := cQ a (cI (cM a h) (cM a d))
  let SubL := cQ a (cI (cM h a) (cM d a))
  have hA : CGB2Proof (cI (cI Sub (cI SubL cF)) (cE d h)) := gb2_cA34Q a d h had hah
  have hsub : CGB2Proof (cI (cI (cE d h) cF) Sub) := by
    refine @cGB2ProvL_imp_intro [] _ _ ?_
    refine gb2_cAnd_left (b := SubL) ?_
    exact cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hA) (cGB2ProvL_head _ _)))
  have hT := gb2_cT a (cI (cM a h) (cM a d)) (by rw [cPureMem_cI, cPureMem_cM, cPureMem_cM]; rfl)
  exact gb2_cComp hsub hT

/-- `¬E(d,h) → (M'(h,a) → M'(d,a))` for `a ∉ {d, h}`. -/
theorem gb2_cA4f (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE d h) cF) (cI (cM h a) (cM d a))) := by
  let Sub := cQ a (cI (cM a h) (cM a d))
  let SubL := cQ a (cI (cM h a) (cM d a))
  have hA : CGB2Proof (cI (cI Sub (cI SubL cF)) (cE d h)) := gb2_cA34Q a d h had hah
  have hsub : CGB2Proof (cI (cI (cE d h) cF) SubL) := by
    refine @cGB2ProvL_imp_intro [] _ _ ?_
    refine gb2_cAnd_right (a := Sub) ?_
    exact cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hA) (cGB2ProvL_head _ _)))
  have hT := gb2_cT a (cI (cM h a) (cM d a)) (by rw [cPureMem_cI, cPureMem_cM, cPureMem_cM]; rfl)
  exact gb2_cComp hsub hT

/-! ### 4.7 Membership-style view: `cMt p q := ¬M'(q, p)` (`p ∈ q`) -/

/-- Positive membership `p ∈ q` as the code `¬M'(q, p)`. -/
def cMt (p q : Nat) : Nat := cI (cM q p) cF

theorem cPureMem_cMt (p q : Nat) : cPureMem (cMt p q) = true := by
  rw [cMt, cPureMem_cI, cPureMem_cM, cPureMem_cF]; rfl

theorem cUsesVar_cMt (v p q : Nat) : cUsesVar v (cMt p q) = (natEq v q || natEq v p) := by
  rw [cMt, cUsesVar_cI, cUsesVar_cM, cUsesVar_cF, Bool.or_false]

/-- Contraposition `(a → b) → (¬b → ¬a)`. -/
theorem gb2_cContra (a b : Nat) : CGB2Proof (cI (cI a b) (cI (cI b cF) (cI a cF))) := gb2_cB a b cF

/-- Contraposition of negations `(¬a → ¬b) → (b → a)`. -/
theorem gb2_cContraN (a b : Nat) : CGB2Proof (cI (cI (cI a cF) (cI b cF)) (cI b a)) := by
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  refine cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a)) (cGB2ProvL_imp_intro ?_)
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))
    (cGB2ProvL_head _ _)) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

/-- Template `A3_fwd(a,d,h)`: `¬E(h,d) → (a ∈ h → a ∈ d)` for `a ∉ {d, h}`. -/
theorem t_A3f (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE h d) cF) (cI (cMt a h) (cMt a d))) :=
  gb2_cComp (gb2_cA4f a h d hah had) (gb2_cContra (cM d a) (cM h a))

/-- Template `A4_fwd(a,d,h)`: `¬E(h,d) → (h ∈ a → d ∈ a)` for `a ∉ {d, h}`. -/
theorem t_A4f (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    CGB2Proof (cI (cI (cE h d) cF) (cI (cMt h a) (cMt d a))) :=
  gb2_cComp (gb2_cA3f a h d hah had) (gb2_cContra (cM a d) (cM a h))

/-! ### 4.8 Template-shaped `G_B2` hull (`a` = hull-formula code) -/

def tBin (φ a d : Nat) : Nat := cQ d (cI φ (cI (cMt d a) cF))
def tB (φ a d : Nat) : Nat := cQ d (cI φ (cI (tBin φ a d) cF))
def tSub (a d h : Nat) : Nat := cQ a (cI (cMt a h) (cMt a d))
def tS (φ a d h : Nat) : Nat := cQ h (cI (tSub a d h) (tB φ a d))
def tP (φ a d h : Nat) : Nat := cQ d (cI (cQ h (cI (tS φ a d h) (cI φ cF))) (cI (cMt d a) cF))
def tCore (φ a d h : Nat) : Nat := cQ a (cI (tP φ a d h) (cI (tB φ a d) cF))

theorem gb2_cImpCongr {a a' b b' : Nat} (ha : CGB2Proof (cI a' a)) (hb : CGB2Proof
    (cI b b')) :
    CGB2Proof (cI (cI a b) (cI a' b')) :=
  gb2_cComp (CGB2Proof.mp (gb2_cB a' a b) ha) (CGB2Proof.mp (gb2_cB' a' b b') hb)

theorem gb2_cNegCongr {a b : Nat} (h : CGB2Proof (cI a b)) :
    CGB2Proof (cI (cI b cF) (cI a cF)) :=
  CGB2Proof.mp (gb2_cContra a b) h

private theorem t_HB_to_tB (φ d : Nat) : CGB2Proof (cI (cHB φ d) (tB φ φ d)) := by
  refine gb2_cRM d _ _ (gb2_cImpCongr (gb2_cId φ) (gb2_cNegCongr ?_))
  exact gb2_cRM d _ _ (gb2_cImpCongr (gb2_cId φ) (gb2_cDne (cM φ d)))

private theorem t_tSub_to_cSubQ (φ d h : Nat) : CGB2Proof (cI (tSub φ d h) (cSubQ φ h d)) :=
  gb2_cRM φ _ _ (gb2_cContraN (cM h φ) (cM d φ))

/-- Template `¬core(φ, a := φ, d, h)` from the gated `G(φ, h, d)`. -/
theorem t_GB2 (φ d h : Nat) (hd : φ ≠ d) (hh : φ ≠ h) :
    CGB2Proof (cI (tCore φ φ d h) cF) := by
  have hS : CGB2Proof (cI (cQ h (cI (cSubQ φ h d) (cHB φ d))) (tS φ φ d h)) :=
    gb2_cRM h _ _ (gb2_cImpCongr (t_tSub_to_cSubQ φ d h) (t_HB_to_tB φ d))
  have hHS : CGB2Proof (cI (cQ h (cI (tS φ φ d h) (cI φ cF))) (cHS φ h d)) := by
    refine gb2_cRM h _ _ ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hS) (cGB2ProvL_head _ _))) (cGB2ProvL_mem (List.Mem.tail _
        (List.Mem.head _)))
  have hP : CGB2Proof (cI (cHP φ h d) (tP φ φ d h)) :=
    gb2_cRM d _ _ (gb2_cImpCongr hHS (gb2_cDni (cM φ d)))
  have hcore : CGB2Proof (cI (tCore φ φ d h) (cCoreQ φ h d)) := by
    refine gb2_cRM φ _ _ ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hP) (cGB2ProvL_head _ _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (t_HB_to_tB φ d)) (cGB2ProvL_mem (List.Mem.tail _
        (List.Mem.head _))))
  exact gb2_cComp hcore (gb2_cHull φ h d hh hd)

/-! ### 4.9 Template derivations: `P → ∀d(¬φ → d ∉ a)`, antimonotone renaming, quantifier-free
elimination -/

/-- `P → ∀d.(¬φ → ¬(d ∈ a))` (needs the inner `S`-variable `h` unused in `φ`). -/
theorem t_P_nphi (φ a d h : Nat) (hp : cPureMem φ = true) (hh : cUsesVar h φ = false) :
    CGB2Proof (cI (tP φ a d h) (cQ d (cI (cI φ cF) (cI (cMt d a) cF)))) := by
  have hn : CGB2Proof (cI (cI φ cF) (cQ h (cI (tS φ a d h) (cI φ cF)))) :=
    gb2_cComp (gb2_cVacQuant_neg h φ hp hh) (gb2_cRM h _ _ (gb2_cK (cI φ cF) (tS φ a d h)))
  exact gb2_cRM d _ _ (CGB2Proof.mp (gb2_cB _ _ _) hn)

/-- Antimonotone renaming `∀x(A1x → ¬A2x) → (A1y → ¬A2y)` from `y ⇒ x` transports under `¬E(y,x)`.
-/
theorem t_antimono (x y A1x A2x A1y A2y : Nat)
    (hv1 : CGB2Proof (cI A1y (cQ x A1y))) (hv2 : CGB2Proof (cI A2y (cQ x A2y)))
    (f1 : CGB2Proof (cI (cI (cE y x) cF) (cI A1y A1x)))
    (f2 : CGB2Proof (cI (cI (cE y x) cF) (cI A2y A2x))) :
    CGB2Proof (cI (cQ x (cI A1x (cI A2x cF))) (cI A1y (cI A2y cF))) := by
  have hinner : CGB2Proof (cI (cI A1x (cI A2x cF)) (cI A1y (cI A2y (cE y x)))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    refine cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _)) (cGB2ProvL_imp_intro ?_)
    -- context: [¬E, A2y, A1y, A1x → ¬A2x]
    have h1 : cGB2ProvL [cI (cE y x) cF, A2y, A1y, cI A1x (cI A2x cF)] A1x :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof f1) (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have h2 : cGB2ProvL [cI (cE y x) cF, A2y, A1y, cI A1x (cI A2x cF)] A2x :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof f2) (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h1) h2
  have hq : CGB2Proof (cI (cQ x (cI A1x (cI A2x cF))) (cQ x (cI A1y (cI A2y (cE y x))))) :=
    gb2_cRM x _ _ hinner
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  -- context: [A2y, A1y, Q_x(...)]
  have hq1 : cGB2ProvL [A2y, A1y, cQ x (cI A1x (cI A2x cF))] (cQ x (cI A1y (cI A2y (cE y x)))) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hq) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
  have hqa : cGB2ProvL [A2y, A1y, cQ x (cI A1x (cI A2x cF))] (cQ x A1y) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hv1) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hqb : cGB2ProvL [A2y, A1y, cQ x (cI A1x (cI A2x cF))] (cQ x A2y) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hv2) (cGB2ProvL_head _ _)
  have hq2 :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 A1y x (cI A2y (cE y x)))) hqa) hq1
  have hq3 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 A2y x (cE y x))) hqb) hq2
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.axA2 y x)) hq3

/-- Generalized antimonotone renaming `∀x(A1x → ¬A2x) → ∀y(A1y → ¬A2y)`. -/
theorem t_antimono_gen (x y A1x A2x A1y A2y : Nat)
    (hv1 : CGB2Proof (cI A1y (cQ x A1y))) (hv2 : CGB2Proof (cI A2y (cQ x A2y)))
    (hvy : CGB2Proof (cI (cQ x (cI A1x (cI A2x cF))) (cQ y (cQ x (cI A1x (cI A2x cF))))))
    (f1 : CGB2Proof (cI (cI (cE y x) cF) (cI A1y A1x)))
    (f2 : CGB2Proof (cI (cI (cE y x) cF) (cI A2y A2x))) :
    CGB2Proof (cI (cQ x (cI A1x (cI A2x cF))) (cQ y (cI A1y (cI A2y cF)))) :=
  gb2_cComp hvy (gb2_cRM y _ _ (t_antimono x y A1x A2x A1y A2y hv1 hv2 f1 f2))

/-- Core of the quantifier-free elimination `∀w(Aw → Bw) → (Au → Bu)` (template `p_qf_elim_imp`),
with an arbitrary hull formula `φ ↔ Au ∧ ¬Bu` whose code `a := φ` is fresh. -/
theorem t_qf_elim_core (w u Aw Bw Au Bu φ hh : Nat)
    (hφp : cPureMem φ = true) (hφu : φ ≠ u) (hφh : φ ≠ hh) (hhφ : cUsesVar hh φ = false)
    (hE1 : CGB2Proof (cI φ Au)) (hE2 : CGB2Proof (cI φ (cI Bu cF)))
    (hI : CGB2Proof (cI Au (cI (cI Bu cF) φ)))
    (fA : CGB2Proof (cI (cI (cE u w) cF) (cI Au Aw)))
    (fB : CGB2Proof (cI (cI (cE w u) cF) (cI Bw Bu)))
    (fMw : CGB2Proof (cI (cI (cE w u) cF) (cI (cMt w φ) (cMt u φ))))
    (fMu : CGB2Proof (cI (cI (cE u w) cF) (cI (cMt u φ) (cMt w φ))))
    (v1 : CGB2Proof (cI Bw (cQ u Bw))) (v2 : CGB2Proof (cI (cMt w φ) (cQ u (cMt w φ))))
    (v3 : CGB2Proof (cI Au (cQ w Au))) (v4 : CGB2Proof (cI (cMt u φ) (cQ w (cMt u φ))))
    (v5 : CGB2Proof (cI (cQ u (cI Bu (cI (cMt u φ) cF))) (cQ w (cQ u (cI Bu (cI (cMt u φ) cF))))))
    (v6 : CGB2Proof (cI (cQ w (cI Aw (cI (cMt w φ) cF))) (cQ u (cQ w (cI Aw (cI (cMt w φ) cF))))))
    (vH1 : CGB2Proof (cI (cQ w (cI Aw Bw)) (cQ φ (cQ w (cI Aw Bw)))))
    (vH2 : CGB2Proof (cI Au (cQ φ Au))) (vH3 : CGB2Proof (cI (cI Bu cF) (cQ φ (cI Bu cF)))) :
    CGB2Proof (cI (cQ w (cI Aw Bw)) (cI Au Bu)) := by
  let P := tP φ φ u hh
  let B := tB φ φ u
  let Mu := cMt u φ
  let Mw := cMt w φ
  -- (i)+(ii): P → ∀u(Bu → ¬Mu)
  have hP1 : CGB2Proof (cI P (cQ u (cI Bu (cI Mu cF)))) := by
    refine gb2_cComp (t_P_nphi φ φ u hh hφp hhφ) (gb2_cRM u _ _ ?_)
    exact CGB2Proof.mp (gb2_cB Bu (cI φ cF) (cI Mu cF))
      (gb2_cComp (gb2_cDni Bu) (gb2_cContra φ (cI Bu cF) |> fun h => CGB2Proof.mp h hE2))
  -- (iii): ∀u(Bu → ¬Mu) → ∀w(Bw → ¬Mw)
  have hP2 : CGB2Proof (cI (cQ u (cI Bu (cI Mu cF))) (cQ w (cI Bw (cI Mw cF)))) :=
    t_antimono_gen u w Bu Mu Bw Mw v1 v2 v5 fB fMw
  -- (v): ∀w(Aw → ¬Mw) → ∀u(Au → ¬Mu)
  have hP3 : CGB2Proof (cI (cQ w (cI Aw (cI Mw cF))) (cQ u (cI Au (cI Mu cF)))) :=
    t_antimono_gen w u Aw Mw Au Mu v3 v4 v6 fA fMu
  -- (iv): ∀w(Aw → Bw) → ∀w(Bw → ¬Mw) → ∀w(Aw → ¬Mw)
  have hcomb :
    CGB2Proof (cI (cQ w (cI Aw Bw)) (cI (cQ w (cI Bw (cI Mw cF))) (cQ w (cI Aw (cI Mw cF))))) := by
    have hb := gb2_cRM w _ _ (gb2_cB Aw Bw (cI Mw cF))
    have hA1 : CGB2Proof (cI (cQ w (cI (cI Bw (cI Mw cF)) (cI Aw (cI Mw cF))))
        (cI (cQ w (cI Bw (cI Mw cF))) (cQ w (cI Aw (cI Mw cF))))) :=
      CGB2Proof.mp (gb2_cSwap (cQ w (cI Bw (cI Mw cF)))
        (cQ w (cI (cI Bw (cI Mw cF)) (cI Aw (cI Mw cF)))) (cQ w (cI Aw (cI Mw cF))))
        (gb2_cAxA1 (cI Bw (cI Mw cF)) w (cI Aw (cI Mw cF)))
    exact gb2_cComp hb hA1
  -- (vi): ∀u(Au → ¬Mu) → ∀u(φ → ¬Mu) = bin
  have hw2 : CGB2Proof (cI (cQ u (cI Au (cI Mu cF))) (tBin φ φ u)) :=
    gb2_cRM u _ _ (CGB2Proof.mp (gb2_cB φ Au (cI Mu cF)) hE1)
  -- (vii): B → (φ → ¬bin)
  have hBT : CGB2Proof (cI B (cI φ (cI (tBin φ φ u) cF))) := by
    refine gb2_cT u _ ?_
    rw [cPureMem_cI, cPureMem_cI, cPureMem_cF, hφp, tBin, cPureMem_cQ, cPureMem_cI, hφp,
      cPureMem_cI,
      cPureMem_cMt, cPureMem_cF]; rfl
  -- (viii): [H1, H2, H3] ⊢ P → ¬B
  have hcore : cGB2ProvL [cI Bu cF, Au, cQ w (cI Aw Bw)] (cI P (cI B cF)) := by
    refine cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_)
    -- context [B, P, ¬Bu, Au, H1]
    have hqwb : cGB2ProvL [B, P, cI Bu cF, Au, cQ w (cI Aw Bw)] (cQ w (cI Bw (cI Mw cF))) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof hP2)
        (cGB2ProvL_mp (cGB2ProvL_of_proof hP1) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))
    have hqwa : cGB2ProvL [B, P, cI Bu cF, Au, cQ w (cI Aw Bw)] (cQ w (cI Aw (cI Mw cF))) :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hcomb)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))))) hqwb
    have hbin : cGB2ProvL [B, P, cI Bu cF, Au, cQ w (cI Aw Bw)] (tBin φ φ u) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof hw2) (cGB2ProvL_mp (cGB2ProvL_of_proof hP3) hqwa)
    have hφ : cGB2ProvL [B, P, cI Bu cF, Au, cQ w (cI Aw Bw)] φ :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hI)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hBT) (cGB2ProvL_head _ _))
      hφ) hbin
  have hvac : ∀ c ∈ [cI Bu cF, Au, cQ w (cI Aw Bw)], CGB2Proof (cI c (cQ φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact vH3
    · exact vH2
    · exact vH1
  have hgen : cGB2ProvL [cI Bu cF, Au, cQ w (cI Aw Bw)] (tCore φ φ u hh) :=
    cGB2ProvL_gen_vac φ hvac hcore
  have hbot : cGB2ProvL [cI Bu cF, Au, cQ w (cI Aw Bw)] cF :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_GB2 φ u hh hφu hφh)) hgen
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne Bu)) (cGB2ProvL_imp_intro hbot)

/-- Padded quantifier-free elimination `∀w(Aw → Bw) → (Au → Bu)` for pure atoms `Aw, Bw, Au, Bu`
with all variables `< N`, given the two transports under `¬E`. -/
theorem t_qf_elim (w u Aw Bw Au Bu N : Nat)
    (hpAw : cPureMem Aw = true) (hpBw : cPureMem Bw = true) (hpAu : cPureMem Au = true)
    (hpBu : cPureMem Bu = true) (hwN : w < N) (huN : u < N) (hwu : w ≠ u)
    (hN : ∀ v, N ≤ v → cUsesVar v Aw = false ∧ cUsesVar v Bw = false ∧ cUsesVar v Au = false ∧
      cUsesVar v Bu = false)
    (hBw_u : cUsesVar u Bw = false) (hAw_u : cUsesVar u Aw = false)
    (hAu_w : cUsesVar w Au = false) (hBu_w : cUsesVar w Bu = false)
    (fA : CGB2Proof (cI (cI (cE u w) cF) (cI Au Aw)))
    (fB : CGB2Proof (cI (cI (cE w u) cF) (cI Bw Bu))) :
    CGB2Proof (cI (cQ w (cI Aw Bw)) (cI Au Bu)) := by
  let φ := cI (cQ N 0) (cAnd Au (cI Bu cF))
  have hNφ : N < φ := Nat.lt_of_lt_of_le (right_lt_cQ N 0) (left_le_cI _ _)
  have hφN := hN φ (Nat.le_of_lt hNφ)
  have hφu : φ ≠ u := by omega
  have hφw : φ ≠ w := by omega
  have hp : cPureMem φ = true := by
    simp only [φ, cAnd, cPureMem_cI, cPureMem_cQ, cPureMem_zero, cPureMem_cF, hpAu, hpBu,
      Bool.and_self]
  have hgenN : CGB2Proof (cQ N 0) := CGB2Proof.gen N CGB2Proof.ax0
  have hE0 : cGB2ProvL [φ] (cAnd Au (cI Bu cF)) :=
    cGB2ProvL_mp (cGB2ProvL_head _ _) (cGB2ProvL_of_proof hgenN)
  have hE1 : CGB2Proof (cI φ Au) := cGB2ProvL_imp_intro (gb2_cAnd_left hE0)
  have hE2 : CGB2Proof (cI φ (cI Bu cF)) := cGB2ProvL_imp_intro (gb2_cAnd_right hE0)
  have hI : CGB2Proof (cI Au (cI (cI Bu cF) φ)) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact gb2_cAnd_intro (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have fMw : CGB2Proof (cI (cI (cE w u) cF) (cI (cMt w φ) (cMt u φ))) := t_A4f φ u w hφu hφw
  have fMu : CGB2Proof (cI (cI (cE u w) cF) (cI (cMt u φ) (cMt w φ))) := t_A4f φ w u hφw hφu
  have v1 : CGB2Proof (cI Bw (cQ u Bw)) := gb2_cVacQuant u Bw hpBw hBw_u
  have v2 : CGB2Proof (cI (cMt w φ) (cQ u (cMt w φ))) :=
    gb2_cVacQuant u _ (cPureMem_cMt w φ) (by
      rw [cUsesVar_cMt, natEq_false_of_ne (Ne.symm hφu), natEq_false_of_ne (Ne.symm hwu)]; rfl)
  have v3 : CGB2Proof (cI Au (cQ w Au)) := gb2_cVacQuant w Au hpAu hAu_w
  have v4 : CGB2Proof (cI (cMt u φ) (cQ w (cMt u φ))) :=
    gb2_cVacQuant w _ (cPureMem_cMt u φ) (by
      rw [cUsesVar_cMt, natEq_false_of_ne (Ne.symm hφw), natEq_false_of_ne hwu]; rfl)
  have v5 :
    CGB2Proof (cI (cQ u (cI Bu (cI (cMt u φ) cF))) (cQ w (cQ u (cI Bu (cI (cMt u φ) cF))))) :=
    gb2_cVacQuant w _
      (by simp only [cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cF, hpBu, Bool.and_self])
      (by simp only [cUsesVar_cQ, cUsesVar_cI, cUsesVar_cMt, cUsesVar_cF, hBu_w,
            natEq_false_of_ne hwu, natEq_false_of_ne (Ne.symm hφw), Bool.or_self])
  have v6 :
    CGB2Proof (cI (cQ w (cI Aw (cI (cMt w φ) cF))) (cQ u (cQ w (cI Aw (cI (cMt w φ) cF))))) :=
    gb2_cVacQuant u _
      (by simp only [cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cF, hpAw, Bool.and_self])
      (by simp only [cUsesVar_cQ, cUsesVar_cI, cUsesVar_cMt, cUsesVar_cF, hAw_u,
            natEq_false_of_ne (Ne.symm hwu), natEq_false_of_ne (Ne.symm hφu), Bool.or_self])
  have vH1 : CGB2Proof (cI (cQ w (cI Aw Bw)) (cQ φ (cQ w (cI Aw Bw)))) :=
    gb2_cVacQuant φ _ (by simp only [cPureMem_cQ, cPureMem_cI, hpAw, hpBw, Bool.and_self])
      (by simp only [cUsesVar_cQ, cUsesVar_cI, hφN.1, hφN.2.1, natEq_false_of_ne hφw, Bool.or_self])
  have vH2 : CGB2Proof (cI Au (cQ φ Au)) := gb2_cVacQuant φ Au hpAu hφN.2.2.1
  have vH3 : CGB2Proof (cI (cI Bu cF) (cQ φ (cI Bu cF))) :=
    gb2_cVacQuant_neg φ Bu hpBu hφN.2.2.2
  exact t_qf_elim_core w u Aw Bw Au Bu φ (φ + 1) hp hφu (by omega) (cUsesVar_of_le (Nat.le_succ φ))
    hE1 hE2 hI fA fB fMw fMu v1 v2 v3 v4 v5 v6 vH1 vH2 vH3

/-! ### 4.10 Template forward-substitution relation `Fwd(w, h, d)` -/

/-- `Fwd(w, h, d) := ∀w(w ∈ h → w ∈ d) ∧ ∀w(h ∈ w → d ∈ w)`. -/
def tFwd (w h d : Nat) : Nat :=
  cAnd (cQ w (cI (cMt w h) (cMt w d))) (cQ w (cI (cMt h w) (cMt d w)))

/-- Template `A34Q_raw(w, d, h)`: `(Sub_t → ¬SubL_t) → E(h, d)` (from our `A34Q(w, h, d)`). -/
theorem t_A34Qraw (w d h : Nat) (hwd : w ≠ d) (hwh : w ≠ h) :
    CGB2Proof (cI (cI (cQ w (cI (cMt w h) (cMt w d))) (cI (cQ w (cI (cMt h w) (cMt d w))) cF))
      (cE h d)) := by
  have hA : CGB2Proof (cA34Q w h d) := gb2_cA34Q w h d hwh hwd
  have hV : CGB2Proof (cI (cQ w (cI (cM d w) (cM h w))) (cQ w (cI (cMt w h) (cMt w d)))) :=
    gb2_cRM w _ _ (gb2_cContra (cM d w) (cM h w))
  have hU : CGB2Proof (cI (cQ w (cI (cM w d) (cM w h))) (cQ w (cI (cMt h w) (cMt d w)))) :=
    gb2_cRM w _ _ (gb2_cContra (cM w d) (cM w h))
  refine gb2_cComp ?_ hA
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  exact cGB2ProvL_mp
    (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hV) (cGB2ProvL_head _ _)))
    (cGB2ProvL_mp (cGB2ProvL_of_proof hU) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))

/-- Existence of forward image `∃ d, Fwd(w, h, d)` encoded as `¬∀ d, ¬Fwd(w, h, d)`. -/
theorem t_exFwd (w h d : Nat) (hwh : w ≠ h) (hwd : w ≠ d) :
    CGB2Proof (cI (cQ d (cI (tFwd w h d) cF)) cF) := by
  have h1 : CGB2Proof (cI (cI (tFwd w h d) cF) (cE h d)) :=
    gb2_cComp (gb2_cDne _) (t_A34Qraw w d h hwd hwh)
  exact gb2_cComp (gb2_cRM d _ _ h1) (CGB2Proof.axA2 h d)

private theorem cUsesVar_cMt_false {v p q : Nat} (hp : v ≠ p) (hq : v ≠ q) :
    cUsesVar v (cMt p q) = false := by
  rw [cUsesVar_cMt, natEq_false_of_ne hq, natEq_false_of_ne hp]; rfl

/-- Template `FwdM_A3_fwd(w, h, d, u)`: `Fwd(w,h,d) → (u ∈ h → u ∈ d)` (`h, d, u` distinct, `w ∉ {h,
d}`). -/
theorem t_Fwd_A3f (w h d u : Nat) (_hhd : h ≠ d) (hhu : h ≠ u) (hdu : d ≠ u) (hwh : w ≠
    h) (hwd : w ≠ d) :
    CGB2Proof (cI (tFwd w h d) (cI (cMt u h) (cMt u d))) := by
  have hl : CGB2Proof (cI (tFwd w h d) (cQ w (cI (cMt w h) (cMt w d)))) :=
    gb2_cAnd_elimL (cQ w (cI (cMt w h) (cMt w d))) (cQ w (cI (cMt h w) (cMt d w)))
  if hwu : w = u then
    subst hwu
    exact gb2_cComp hl (gb2_cT w _ (by rw [cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl))
  else
    let N := max (max w u) (max h d) + 1
    refine gb2_cComp hl (t_qf_elim w u (cMt w h) (cMt w d) (cMt u h) (cMt u d) N
      (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _)
      (by omega) (by omega) hwu ?_ (cUsesVar_cMt_false (Ne.symm hwu) (by omega))
      (cUsesVar_cMt_false (Ne.symm hwu) (by omega)) (cUsesVar_cMt_false hwu hwh)
      (cUsesVar_cMt_false hwu hwd) (t_A4f h w u (Ne.symm hwh) hhu) (t_A4f d u w hdu (Ne.symm hwd)))
    intro v hv
    exact ⟨cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega)⟩

/-- Template `FwdM_A4_fwd(w, h, d, u)`: `Fwd(w,h,d) → (h ∈ u → d ∈ u)` (`h, d, u` distinct, `w ∉ {h,
d}`). -/
theorem t_Fwd_A4f (w h d u : Nat) (_hhd : h ≠ d) (hhu : h ≠ u) (hdu : d ≠ u) (hwh : w ≠
    h) (hwd : w ≠ d) :
    CGB2Proof (cI (tFwd w h d) (cI (cMt h u) (cMt d u))) := by
  have hr : CGB2Proof (cI (tFwd w h d) (cQ w (cI (cMt h w) (cMt d w)))) :=
    gb2_cAnd_elimR (cQ w (cI (cMt w h) (cMt w d))) (cQ w (cI (cMt h w) (cMt d w)))
  if hwu : w = u then
    subst hwu
    exact gb2_cComp hr (gb2_cT w _ (by rw [cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl))
  else
    let N := max (max w u) (max h d) + 1
    refine gb2_cComp hr (t_qf_elim w u (cMt h w) (cMt d w) (cMt h u) (cMt d u) N
      (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _)
      (by omega) (by omega) hwu ?_ (cUsesVar_cMt_false (by omega) (Ne.symm hwu))
      (cUsesVar_cMt_false (by omega) (Ne.symm hwu)) (cUsesVar_cMt_false hwh hwu)
      (cUsesVar_cMt_false hwd hwu) (t_A3f h w u (Ne.symm hwh) hhu) (t_A3f d u w hdu (Ne.symm hwd)))
    intro v hv
    exact ⟨cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega)⟩

/-- Template `prove_FwdM_rev` core: `Fwd(w,x,y) → (My → Mx)` from the transport `¬E(y,x) → (My →
Mx)`,
via the `G_B2` hull at the padded formula `φ := ∀N.0 → ¬(Fwd(w,x,y) → Mx)`. -/
theorem t_Fwd_rev_core (w x y Mx My N : Nat)
    (hpMx : cPureMem Mx = true) (hpMy : cPureMem My = true)
    (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) (_hwN : w < N) (_hxN : x < N) (_hyN : y < N)
    (hN : ∀ v, N ≤ v → cUsesVar v Mx = false ∧ cUsesVar v My = false)
    (hxMy : cUsesVar x My = false)
    (fm : CGB2Proof (cI (cI (cE y x) cF) (cI My Mx))) :
    CGB2Proof (cI (tFwd w x y) (cI My Mx)) := by
  let F := tFwd w x y
  let φ := cI (cQ N 0) (cI (cI F Mx) cF)
  have hNφ : N < φ := Nat.lt_of_lt_of_le (right_lt_cQ N 0) (left_le_cI _ _)
  have hφx : φ ≠ x := by omega
  have hφy : φ ≠ y := by omega
  have hpF : cPureMem F = true := by
    simp only [F, tFwd, cAnd, cPureMem_cI, cPureMem_cQ, cPureMem_cMt, cPureMem_cF, Bool.and_self]
  have hp : cPureMem φ = true := by
    simp only [φ, cPureMem_cI, cPureMem_cQ, cPureMem_zero, cPureMem_cF, hpF, hpMx, Bool.and_self]
  have hpn : cPureMem (cI φ cF) = true := by rw [cPureMem_cI, hp, cPureMem_cF]; rfl
  have hgenN : CGB2Proof (cQ N 0) := CGB2Proof.gen N CGB2Proof.ax0
  have hE : CGB2Proof (cI φ (cI (cI F Mx) cF)) :=
    cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_head φ []) (cGB2ProvL_of_proof hgenN))
  have hI : CGB2Proof (cI (cI (cI F Mx) cF) φ) := gb2_cK _ _
  -- 1. P → ∀x(x ∈ φ → ¬Mx)
  have hmx : CGB2Proof (cI Mx (cI φ cF)) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hE) (cGB2ProvL_head _ _))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cK Mx F)) (cGB2ProvL_mem (List.Mem.tail _
        (List.Mem.head _))))
  have hs1 : CGB2Proof (cI (cI (cI φ cF) (cI (cMt x φ) cF)) (cI (cMt x φ) (cI Mx cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hmx) (cGB2ProvL_head _ _)))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hPQ : CGB2Proof (cI (tP φ φ x (φ + 1)) (cQ x (cI (cMt x φ) (cI Mx cF)))) :=
    gb2_cComp (t_P_nphi φ φ x (φ + 1) hp (cUsesVar_of_le (Nat.le_succ φ))) (gb2_cRM x _ _ hs1)
  -- 2. ∀x(x ∈ φ → ¬Mx) → (y ∈ φ → ¬My)
  have hQe : CGB2Proof (cI (cQ x (cI (cMt x φ) (cI Mx cF))) (cI (cMt y φ) (cI My cF))) :=
    t_antimono x y (cMt x φ) Mx (cMt y φ) My
      (gb2_cVacQuant x _ (cPureMem_cMt y φ) (cUsesVar_cMt_false hxy (Ne.symm hφx)))
      (gb2_cVacQuant x My hpMy hxMy) (t_A4f φ x y hφx hφy) fm
  -- 3. ¬(y ∈ φ) → ∀x.bin
  have hFx : CGB2Proof (cI φ F) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne F))
      (cGB2ProvL_imp_intro ?_))
    have himp : cGB2ProvL [cI F cF, φ] (cI F Mx) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.mp
        (gb2_cB' F cF Mx) (gb2_cExFalso Mx))) (cGB2ProvL_head _ _)
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hE) (cGB2ProvL_mem (List.Mem.tail _
      (List.Mem.head _)))) himp
  have hcomb : CGB2Proof (cI (cI (cMt y φ) cF) (cI φ (cI (cMt x φ) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    have hf : cGB2ProvL [cMt x φ, φ, cI (cMt y φ) cF] F :=
      cGB2ProvL_mp (cGB2ProvL_of_proof hFx) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    have hy : cGB2ProvL [cMt x φ, φ, cI (cMt y φ) cF] (cMt y φ) :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_Fwd_A4f w x y φ hxy (Ne.symm hφx)
        (Ne.symm hφy) hwx hwy)) hf)
        (cGB2ProvL_head _ _)
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hy
  have hvn : CGB2Proof (cI (cI (cMt y φ) cF) (cQ x (cI (cMt y φ) cF))) :=
    gb2_cVacQuant_neg x (cMt y φ) (cPureMem_cMt _ _) (cUsesVar_cMt_false hxy (Ne.symm hφx))
  have hnq : CGB2Proof (cI (cI (cMt y φ) cF) (tBin φ φ x)) := gb2_cComp hvn (gb2_cRM x _ _ hcomb)
  have hnqq : CGB2Proof (cI (cI (cMt y φ) cF) (cQ x (tBin φ φ x))) :=
    gb2_cComp hvn (gb2_cRM x _ _ hnq)
  -- 4. My → ∀x.¬φ
  have h0 : CGB2Proof (cI (tBin φ φ x) (cI (cI φ (cI (tBin φ φ x) cF)) (cI φ cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_head _ _))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hstep : CGB2Proof (cI (cQ x (tBin φ φ x)) (cI (tB φ φ x) (cQ x (cI φ cF)))) := by
    have h1 := gb2_cRM x _ _ h0
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof
        (gb2_cAxA1 (cI φ (cI (tBin φ φ x) cF)) x (cI φ cF))) (cGB2ProvL_head _ _))
      (cGB2ProvL_mp (cGB2ProvL_of_proof h1) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))
  have hbody : cGB2ProvL [cI (cQ x (cI φ cF)) cF, My] (cI (tP φ φ x (φ + 1)) (cI (tB φ φ x) cF)) :=
    by
    refine cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_)
    have hnmy : cGB2ProvL [tB φ φ x, tP φ φ x (φ + 1), cI (cQ x (cI φ cF)) cF,
      My] (cI (cMt y φ) cF) := by
      refine cGB2ProvL_imp_intro ?_
      have hq : cGB2ProvL [cMt y φ, tB φ φ x, tP φ φ x (φ + 1), cI (cQ x (cI φ cF)) cF, My]
          (cQ x (cI (cMt x φ) (cI Mx cF))) :=
        cGB2ProvL_mp (cGB2ProvL_of_proof hPQ) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))
      exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hQe) hq)
        (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _))))))
    have hqq := cGB2ProvL_mp (cGB2ProvL_of_proof hnqq) hnmy
    have hqn := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hstep) hqq) (cGB2ProvL_head _ _)
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hqn
  have hvac : ∀ c ∈ [cI (cQ x (cI φ cF)) cF, My], CGB2Proof (cI c (cQ φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine gb2_cVacQuant_neg φ _ (by rw [cPureMem_cQ]; exact hpn) ?_
      rw [cUsesVar_cQ, cUsesVar_cI, cUsesVar_of_le (Nat.le_refl φ), cUsesVar_cF,
        natEq_false_of_ne hφx]
      rfl
    · exact gb2_cVacQuant φ c hpMy (hN φ (Nat.le_of_lt hNφ)).2
  have hgen := cGB2ProvL_gen_vac φ hvac hbody
  have hbot : cGB2ProvL [cI (cQ x (cI φ cF)) cF, My] cF :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (t_GB2 φ x (φ + 1) hφx (by omega))) hgen
  have hmyq : CGB2Proof (cI My (cQ x (cI φ cF))) :=
    cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _)) (cGB2ProvL_imp_intro hbot))
  -- 5. My → ¬φ
  have hmyn : CGB2Proof (cI My (cI φ cF)) := gb2_cComp hmyq (gb2_cT x (cI φ cF) hpn)
  -- 6. Fwd → (My → Mx)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  have hnn : cGB2ProvL [My, F] (cI F Mx) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cI F Mx)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.mp (gb2_cContra (cI (cI F Mx) cF) φ) hI))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hmyn) (cGB2ProvL_head _ _)))
  exact cGB2ProvL_mp hnn (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

/-- Template `cFwdM_A3_rev`: `Fwd(w,x,y) → (u ∈ y → u ∈ x)`. -/
theorem t_Fwd_rev3 (w x y u : Nat) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hwx : w ≠
    x) (hwy : w ≠ y) :
    CGB2Proof (cI (tFwd w x y) (cI (cMt u y) (cMt u x))) :=
  t_Fwd_rev_core w x y (cMt u x) (cMt u y) (max (max w u) (max x y) + 1) (cPureMem_cMt _ _)
    (cPureMem_cMt _ _) hxy hwx hwy (by omega) (by omega) (by omega)
    (fun v hv => ⟨cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega)⟩)
    (cUsesVar_cMt_false (Ne.symm hux) hxy) (t_A3f u x y hux huy)

/-- Template `cFwdM_A4_rev`: `Fwd(w,x,y) → (y ∈ u → x ∈ u)`. -/
theorem t_Fwd_rev4 (w x y u : Nat) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hwx : w ≠
    x) (hwy : w ≠ y) :
    CGB2Proof (cI (tFwd w x y) (cI (cMt y u) (cMt x u))) :=
  t_Fwd_rev_core w x y (cMt x u) (cMt y u) (max (max w u) (max x y) + 1) (cPureMem_cMt _ _)
    (cPureMem_cMt _ _) hxy hwx hwy (by omega) (by omega) (by omega)
    (fun v hv => ⟨cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega)⟩)
    (cUsesVar_cMt_false hxy (Ne.symm hux)) (t_A4f u x y hux huy)

/-! ### 4.11 Pure-membership equality `cEqMu u x y` (explicit bound variable `u`) -/

/-- `cEqMu u x y := ∀u((u ∈ x ↔ u ∈ y) ∧ (x ∈ u ↔ y ∈ u))`. -/
def cEqMu (u x y : Nat) : Nat :=
  cQ u (cAnd (cIff (cMt u x) (cMt u y)) (cIff (cMt x u) (cMt y u)))

theorem cPureMem_cEqMu (u x y : Nat) : cPureMem (cEqMu u x y) = true := by
  simp only [cEqMu, cIff, cAnd, cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cF, Bool.and_self]

/-- Forward image implies internal equality: `Fwd(w, y, x) → cEqMu u y x`. -/
theorem t_Fwd_to_EqM (w y x u : Nat) (hyx : y ≠ x) (huy : u ≠ y) (hux : u ≠ x)
    (hwy : w ≠ y) (hwx : w ≠ x) (hwu : w ≠ u) :
    CGB2Proof (cI (tFwd w y x) (cEqMu u y x)) := by
  have a3f := t_Fwd_A3f w y x u hyx (Ne.symm huy) (Ne.symm hux) hwy hwx
  have a3r := t_Fwd_rev3 w y x u hyx huy hux hwy hwx
  have a4f := t_Fwd_A4f w y x u hyx (Ne.symm huy) (Ne.symm hux) hwy hwx
  have a4r := t_Fwd_rev4 w y x u hyx huy hux hwy hwx
  have hbody :
    cGB2ProvL [tFwd w y x] (cAnd (cIff (cMt u y) (cMt u x)) (cIff (cMt y u) (cMt x u))) := by
    have hF := cGB2ProvL_head (tFwd w y x) []
    exact gb2_cAnd_intro
      (gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof a3f) hF) (cGB2ProvL_mp
        (cGB2ProvL_of_proof a3r) hF))
      (gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof a4f) hF) (cGB2ProvL_mp
        (cGB2ProvL_of_proof a4r) hF))
  have hvac : ∀ c ∈ [tFwd w y x], CGB2Proof (cI c (cQ u c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    refine gb2_cVacQuant u _ ?_ ?_
    · simp only [tFwd, cAnd, cPureMem_cI, cPureMem_cQ, cPureMem_cMt, cPureMem_cF, Bool.and_self]
    · simp only [tFwd, cAnd, cUsesVar_cI, cUsesVar_cQ, cUsesVar_cMt, cUsesVar_cF,
        natEq_false_of_ne (Ne.symm hwu), natEq_false_of_ne huy, natEq_false_of_ne hux, Bool.or_self]
  exact cGB2ProvL_gen_vac u hvac hbody

/-- Existence of an internally equal witness: `∃ x, cEqMu u y x` as `¬∀ x, ¬cEqMu u y x`. -/
theorem t_b7 (w y x u : Nat) (hyx : y ≠ x) (huy : u ≠ y) (hux : u ≠ x)
    (hwy : w ≠ y) (hwx : w ≠ x) (hwu : w ≠ u) :
    CGB2Proof (cI (cQ x (cI (cEqMu u y x) cF)) cF) :=
  gb2_cComp (gb2_cRM x _ _ (gb2_cNegCongr (t_Fwd_to_EqM w y x u hyx huy hux hwy hwx hwu)))
    (t_exFwd w y x hwy hwx)

/-! ### 4.12 Quantifier-free instantiation for single `cMt`-holes and `cEqMu` theory -/

/-- `∀w(w ∈ p → w ∈ q) → (u ∈ p → u ∈ q)` for `p, q ∉ {w, u}`. -/
theorem t_qinst1 (w u p q : Nat) (hpw : p ≠ w) (hpu : p ≠ u) (hqw : q ≠ w) (hqu : q ≠ u) :
    CGB2Proof (cI (cQ w (cI (cMt w p) (cMt w q))) (cI (cMt u p) (cMt u q))) := by
  if hwu : w = u then
    subst hwu
    exact gb2_cT w _ (by rw [cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl)
  else
    let N := max (max w u) (max p q) + 1
    refine t_qf_elim w u (cMt w p) (cMt w q) (cMt u p) (cMt u q) N
      (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _)
      (by omega) (by omega) hwu ?_ (cUsesVar_cMt_false (Ne.symm hwu) (Ne.symm hqu))
      (cUsesVar_cMt_false (Ne.symm hwu) (Ne.symm hpu)) (cUsesVar_cMt_false hwu (Ne.symm hpw))
      (cUsesVar_cMt_false hwu (Ne.symm hqw)) (t_A4f p w u hpw hpu) (t_A4f q u w hqu hqw)
    intro v hv
    exact ⟨cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega)⟩

/-- `∀w(p ∈ w → q ∈ w) → (p ∈ u → q ∈ u)` for `p, q ∉ {w, u}`. -/
theorem t_qinst2 (w u p q : Nat) (hpw : p ≠ w) (hpu : p ≠ u) (hqw : q ≠ w) (hqu : q ≠ u) :
    CGB2Proof (cI (cQ w (cI (cMt p w) (cMt q w))) (cI (cMt p u) (cMt q u))) := by
  if hwu : w = u then
    subst hwu
    exact gb2_cT w _ (by rw [cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl)
  else
    let N := max (max w u) (max p q) + 1
    refine t_qf_elim w u (cMt p w) (cMt q w) (cMt p u) (cMt q u) N
      (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _) (cPureMem_cMt _ _)
      (by omega) (by omega) hwu ?_ (cUsesVar_cMt_false (Ne.symm hqu) (Ne.symm hwu))
      (cUsesVar_cMt_false (Ne.symm hpu) (Ne.symm hwu)) (cUsesVar_cMt_false (Ne.symm hpw) hwu)
      (cUsesVar_cMt_false (Ne.symm hqw) hwu) (t_A3f p w u hpw hpu) (t_A3f q u w hqu hqw)
    intro v hv
    exact ⟨cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega),
      cUsesVar_cMt_false (by omega) (by omega), cUsesVar_cMt_false (by omega) (by omega)⟩

/-- Body of `cEqMu`: `(u ∈ x ↔ u ∈ y) ∧ (x ∈ u ↔ y ∈ u)`. -/
abbrev cEqBody (u x y : Nat) : Nat := cAnd (cIff (cMt u x) (cMt u y)) (cIff (cMt x u) (cMt y u))

private theorem eqb_RF (u x y : Nat) : CGB2Proof (cI (cEqBody u x y) (cI (cMt u x) (cMt u y))) :=
  gb2_cComp (gb2_cAnd_elimL _ _) (gb2_cAnd_elimL _ _)
private theorem eqb_RB (u x y : Nat) : CGB2Proof (cI (cEqBody u x y) (cI (cMt u y) (cMt u x))) :=
  gb2_cComp (gb2_cAnd_elimL _ _) (gb2_cAnd_elimR _ _)
private theorem eqb_LF (u x y : Nat) : CGB2Proof (cI (cEqBody u x y) (cI (cMt x u) (cMt y u))) :=
  gb2_cComp (gb2_cAnd_elimR _ _) (gb2_cAnd_elimL _ _)
private theorem eqb_LB (u x y : Nat) : CGB2Proof (cI (cEqBody u x y) (cI (cMt y u) (cMt x u))) :=
  gb2_cComp (gb2_cAnd_elimR _ _) (gb2_cAnd_elimR _ _)

/-- Build `cEqBody` from its four implications (in any context). -/
theorem eqb_intro {L : List Nat} {u x y : Nat}
    (h1 : cGB2ProvL L (cI (cMt u x) (cMt u y))) (h2 : cGB2ProvL L (cI (cMt u y) (cMt u x)))
    (h3 : cGB2ProvL L (cI (cMt x u) (cMt y u))) (h4 : cGB2ProvL L (cI (cMt y u) (cMt x u))) :
    cGB2ProvL L (cEqBody u x y) :=
  gb2_cAnd_intro (gb2_cAnd_intro h1 h2) (gb2_cAnd_intro h3 h4)

private theorem cGB2ProvL_comp {L : List Nat} {a b c : Nat}
    (h1 : cGB2ProvL L (cI a b)) (h2 : cGB2ProvL L (cI b c)) : cGB2ProvL L (cI a c) :=
  cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_tail h2) (cGB2ProvL_mp (cGB2ProvL_tail h1)
    (cGB2ProvL_head _ _)))

theorem t_eqm_refl (u x : Nat) : CGB2Proof (cEqMu u x x) :=
  CGB2Proof.gen u (@eqb_intro [] u x x (gb2_cId _) (gb2_cId _) (gb2_cId _) (gb2_cId _))

theorem t_eqm_symm (u x y : Nat) : CGB2Proof (cI (cEqMu u x y) (cEqMu u y x)) := by
  refine gb2_cRM u _ _ ?_
  have hb := cGB2ProvL_head (cEqBody u x y) []
  exact cGB2ProvL_imp_intro (eqb_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RB u x y)) hb)
    (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RF u x y)) hb)
    (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LB u x y)) hb)
    (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LF u x y)) hb))

theorem t_eqm_trans (u x y z : Nat) :
    CGB2Proof (cI (cEqMu u x y) (cI (cEqMu u y z) (cEqMu u x z))) := by
  have hbody : CGB2Proof (cI (cEqBody u x y) (cI (cEqBody u y z) (cEqBody u x z))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have hxy := cGB2ProvL_mem (L := [cEqBody u y z,
      cEqBody u x y]) (List.Mem.tail _ (List.Mem.head _))
    have hyz := cGB2ProvL_head (cEqBody u y z) [cEqBody u x y]
    exact eqb_intro
      (cGB2ProvL_comp (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RF u x y)) hxy)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RF u y z)) hyz))
      (cGB2ProvL_comp (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RB u y z)) hyz)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_RB u x y)) hxy))
      (cGB2ProvL_comp (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LF u x y)) hxy)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LF u y z)) hyz))
      (cGB2ProvL_comp (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LB u y z)) hyz)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (eqb_LB u x y)) hxy))
  have h1 := gb2_cRM u _ _ hbody
  refine @cGB2ProvL_imp_intro [] _ _ ?_
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (CGB2Proof.mp (gb2_cSwap (cQ u (cEqBody u y z))
    (cQ u (cI (cEqBody u y z) (cEqBody u x z))) (cQ u (cEqBody u x z)))
    (gb2_cAxA1 (cEqBody u y z) u (cEqBody u x z))))
    (cGB2ProvL_mp (cGB2ProvL_of_proof h1) (cGB2ProvL_head _ _))

private theorem eqm_to_q (u x y : Nat) {X : Nat} (h : CGB2Proof (cI (cEqBody u x y) X)) :
    CGB2Proof (cI (cEqMu u x y) (cQ u X)) := gb2_cRM u _ _ h

/-- `x ≡ y → (z ∈ x → z ∈ y)` for `z, u ∉ {x, y}`. -/
theorem t_eqm_RF (u x y z : Nat) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMt z x) (cMt z y))) :=
  gb2_cComp (eqm_to_q u x y (eqb_RF u x y)) (t_qinst1 u z x y (Ne.symm hux) (Ne.symm hzx)
    (Ne.symm huy) (Ne.symm hzy))

/-- `x ≡ y → (z ∈ y → z ∈ x)` for `z, u ∉ {x, y}`. -/
theorem t_eqm_RB (u x y z : Nat) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMt z y) (cMt z x))) :=
  gb2_cComp (eqm_to_q u x y (eqb_RB u x y)) (t_qinst1 u z y x (Ne.symm huy) (Ne.symm hzy)
    (Ne.symm hux) (Ne.symm hzx))

/-- `x ≡ y → (x ∈ z → y ∈ z)` for `z, u ∉ {x, y}`. -/
theorem t_eqm_LF (u x y z : Nat) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMt x z) (cMt y z))) :=
  gb2_cComp (eqm_to_q u x y (eqb_LF u x y)) (t_qinst2 u z x y (Ne.symm hux) (Ne.symm hzx)
    (Ne.symm huy) (Ne.symm hzy))

/-- `x ≡ y → (y ∈ z → x ∈ z)` for `z, u ∉ {x, y}`. -/
theorem t_eqm_LB (u x y z : Nat) (hux : u ≠ x) (huy : u ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMt y z) (cMt x z))) :=
  gb2_cComp (eqm_to_q u x y (eqb_LB u x y)) (t_qinst2 u z y x (Ne.symm huy) (Ne.symm hzy)
    (Ne.symm hux) (Ne.symm hzx))

theorem cUsesVar_cEqMu (v u x y : Nat) :
    cUsesVar v (cEqMu u x y) = (natEq v u || (natEq v x || natEq v u || (natEq v y || natEq v u) ||
      (natEq v u || natEq v x || (natEq v u || natEq v y)))) := by
  simp only [cEqMu, cIff, cAnd, cUsesVar_cQ, cUsesVar_cI, cUsesVar_cMt, cUsesVar_cF, Bool.or_false]
  cases natEq v u <;> cases natEq v x <;> cases natEq v y <;> rfl

theorem cUsesVar_cEqMu_false {v u x y : Nat} (hu : v ≠ u) (hx : v ≠ x) (hy : v ≠ y) :
    cUsesVar v (cEqMu u x y) = false := by
  rw [cUsesVar_cEqMu, natEq_false_of_ne hu, natEq_false_of_ne hx, natEq_false_of_ne hy]; rfl

/-- Alpha-renaming of the bound variable of `cEqMu`. -/
theorem t_eqm_rename (u u2 x y : Nat) (hux : u ≠ x) (huy : u ≠ y) (hu2x : u2 ≠ x) (hu2y : u2 ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cEqMu u2 x y)) := by
  if hu : u2 = u then
    subst hu; exact gb2_cId _
  else
    have hb : cGB2ProvL [cEqMu u x y] (cEqBody u2 x y) := by
      have he := cGB2ProvL_head (cEqMu u x y) []
      exact eqb_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_RF u x y u2 hux huy hu2x hu2y)) he)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_RB u x y u2 hux huy hu2x hu2y)) he)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_LF u x y u2 hux huy hu2x hu2y)) he)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_LB u x y u2 hux huy hu2x hu2y)) he)
    have hvac : ∀ c ∈ [cEqMu u x y], CGB2Proof (cI c (cQ u2 c)) := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact gb2_cVacQuant u2 _ (cPureMem_cEqMu u x y) (cUsesVar_cEqMu_false hu hu2x hu2y)
    exact cGB2ProvL_imp_intro (cGB2ProvL_gen_vac u2 hvac hb)

/-! ### 4.13 Universal instantiation through `cEqMu`-existence -/

/-- `∀x.Px → Py` from a Leibniz transport `y ≡ x → (Px → Py)` (with `¬Py` vacuous in `x`). -/
theorem t_ui_eq (x y u w Px Py : Nat) (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwu : w ≠ u)
    (hvPy : CGB2Proof (cI (cI Py cF) (cQ x (cI Py cF))))
    (leib : CGB2Proof (cI (cEqMu u y x) (cI Px Py))) :
    CGB2Proof (cI (cQ x Px) Py) := by
  have hc : CGB2Proof (cI Px (cI (cI Py cF) (cI (cEqMu u y x) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof leib) (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hq := gb2_cRM x _ _ hc
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne Py))
    (cGB2ProvL_imp_intro ?_))
  -- context [¬Py, Q_x Px]
  have h1 : cGB2ProvL [cI Py cF, cQ x Px] (cQ x (cI (cI Py cF) (cI (cEqMu u y x) cF))) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hq) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have h2 : cGB2ProvL [cI Py cF, cQ x Px] (cQ x (cI Py cF)) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hvPy) (cGB2ProvL_head _ _)
  have h3 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof
    (gb2_cAxA1 (cI Py cF) x (cI (cEqMu u y x) cF))) h2) h1
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_b7 w y x u (Ne.symm hxy) huy hux hwy hwx hwu)) h3

/-! ### 4.14 Diagonal-safe membership `cMemW w u a b := ∃w(w ≡_u a ∧ w ∈ b)` -/

/-- `cMemW w u a b := ¬∀w(cEqMu u w a → M'(b, w))`. -/
def cMemW (w u a b : Nat) : Nat := cI (cQ w (cI (cEqMu u w a) (cM b w))) cF

theorem cPureMem_cMemW (w u a b : Nat) : cPureMem (cMemW w u a b) = true := by
  simp only [cMemW, cPureMem_cI, cPureMem_cQ, cPureMem_cEqMu, cPureMem_cM, cPureMem_cF,
    Bool.and_self]

theorem cUsesVar_cMemW_false {v w u a b : Nat} (hw : v ≠ w) (hu : v ≠ u) (ha : v ≠ a) (hb : v ≠ b) :
    cUsesVar v (cMemW w u a b) = false := by
  simp only [cMemW, cUsesVar_cI, cUsesVar_cQ, cUsesVar_cM, cUsesVar_cF,
    cUsesVar_cEqMu_false hu hw ha,
    natEq_false_of_ne hw, natEq_false_of_ne hb, Bool.or_self]

/-- Basic renaming of `cMemW` for pairwise distinct `w, u, w', u'` outside `{a, b}`. -/
private theorem t_memW_rename_basic (w u w' u' a b : Nat)
    (hwu : w ≠ u) (hww' : w ≠ w') (hwu' : w ≠ u') (_huw' : u ≠ w') (_huu' : u ≠ u') (hw'u' : w' ≠
      u')
    (hwa : w ≠ a) (hwb : w ≠ b) (hua : u ≠ a) (_hub : u ≠ b)
    (hw'a : w' ≠ a) (hw'b : w' ≠ b) (hu'a : u' ≠ a) (_hu'b : u' ≠ b) :
    CGB2Proof (cI (cMemW w u a b) (cMemW w' u' a b)) := by
  let S := max (max (max w u) (max w' u')) (max a b) + 1
  let u0 := S
  let w0 := S + 1
  -- leib: w ≡ w' → (B(w',u') → B(w,u'))
  have hren : CGB2Proof (cI (cEqMu u0 w w') (cEqMu u' w w')) :=
    t_eqm_rename u0 u' w w' (by omega) (by omega) (Ne.symm hwu') (Ne.symm hw'u')
  have heq : CGB2Proof (cI (cEqMu u0 w w') (cI (cEqMu u' w a) (cEqMu u' w' a))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    have h1 : cGB2ProvL [cEqMu u' w a, cEqMu u0 w w'] (cEqMu u' w' w) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_symm u' w w'))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hren) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans u' w' w a)) h1)
      (cGB2ProvL_head _ _)
  have hm : CGB2Proof (cI (cEqMu u0 w w') (cI (cM b w') (cM b w))) :=
    gb2_cComp (t_eqm_LF u0 w w' b (by omega) (by omega) (Ne.symm hwb) (Ne.symm hw'b))
      (gb2_cContraN (cM b w) (cM b w'))
  have hleib :
    CGB2Proof (cI (cEqMu u0 w w') (cI (cI (cEqMu u' w' a) (cM b w')) (cI (cEqMu u' w a)
    (cM b w)))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    have he := cGB2ProvL_mem (L := [cEqMu u' w a, cI (cEqMu u' w' a) (cM b w'), cEqMu u0 w w'])
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have h1 := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof heq) he) (cGB2ProvL_head _ _)
    have h2 := cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) h1
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hm) he) h2
  have hvPy :
    CGB2Proof (cI (cI (cI (cEqMu u' w a) (cM b w)) cF)
    (cQ w' (cI (cI (cEqMu u' w a) (cM b w)) cF))) :=
    gb2_cVacQuant_neg w' _ (by simp only [cPureMem_cI, cPureMem_cEqMu, cPureMem_cM, Bool.and_self])
      (by simp only [cUsesVar_cI, cUsesVar_cM, cUsesVar_cEqMu_false hw'u' (Ne.symm hww') hw'a,
            natEq_false_of_ne hw'b, natEq_false_of_ne (Ne.symm hww'), Bool.or_self])
  have hui : CGB2Proof (cI (cQ w' (cI (cEqMu u' w' a) (cM b w'))) (cI (cEqMu u' w a) (cM b w))) :=
    t_ui_eq w' w u0 w0 _ _ (Ne.symm hww') (by omega) (by omega) (by omega) (by omega)
      (by omega) hvPy hleib
  have hbu : CGB2Proof (cI (cI (cEqMu u' w a) (cM b w)) (cI (cEqMu u w a) (cM b w))) :=
    gb2_cImpCongr (t_eqm_rename u u' w a (Ne.symm hwu) hua (Ne.symm hwu') hu'a) (gb2_cId _)
  have hstep : CGB2Proof (cI (cQ w' (cI (cEqMu u' w' a) (cM b w'))) (cI (cEqMu u w a) (cM b w))) :=
    gb2_cComp hui hbu
  have hvac : ∀ c ∈ [cQ w' (cI (cEqMu u' w' a) (cM b w'))], CGB2Proof (cI c (cQ w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact gb2_cVacQuant w _
      (by simp only [cPureMem_cQ, cPureMem_cI, cPureMem_cEqMu, cPureMem_cM, Bool.and_self])
      (by simp only [cUsesVar_cQ, cUsesVar_cI, cUsesVar_cM, cUsesVar_cEqMu_false hwu' hww' hwa,
            natEq_false_of_ne hww', natEq_false_of_ne hwb, Bool.or_self])
  have hgen :
    CGB2Proof (cI (cQ w' (cI (cEqMu u' w' a) (cM b w'))) (cQ w (cI (cEqMu u w a) (cM b w)))) :=
    cGB2ProvL_imp_intro (cGB2ProvL_gen_vac w hvac (cGB2ProvL_imp_elim (L := []) hstep))
  exact gb2_cNegCongr hgen

/-- General renaming of `cMemW` (bound pair `(w,u)` to `(w',u')`, all outside `{a, b}`). -/
theorem t_memW_rename (w u w' u' a b : Nat) (hwu : w ≠ u) (hw'u' : w' ≠ u')
    (hwa : w ≠ a) (hwb : w ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hw'a : w' ≠ a) (hw'b : w' ≠ b) (hu'a : u' ≠ a) (hu'b : u' ≠ b) :
    CGB2Proof (cI (cMemW w u a b) (cMemW w' u' a b)) := by
  let S := max (max (max w u) (max w' u')) (max a b) + 1
  have h1 :=
    t_memW_rename_basic w u S (S + 1) a b hwu (by omega) (by omega) (by omega) (by omega) (by omega)
    hwa hwb hua hub (by omega) (by omega) (by omega) (by omega)
  have h2 :=
    t_memW_rename_basic S (S +
    1) w' u' a b (by omega) (by omega) (by omega) (by omega) (by omega) hw'u'
    (by omega) (by omega) (by omega) (by omega) hw'a hw'b hu'a hu'b
  exact gb2_cComp h1 h2

/-- `x ≡ y → (mem(x, t) → mem(y, t))` (any `t`). -/
theorem t_memW_cong_s (w u x y t : Nat) (hwu : w ≠ u) (hwx : w ≠ x) (hwy : w ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMemW w u x t) (cMemW w u y t))) := by
  have hb :
    CGB2Proof (cI (cEqMu u x y) (cI (cI (cEqMu u w y) (cM t w)) (cI (cEqMu u w x) (cM t w)))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_trans u w x y)) (cGB2ProvL_head _ _))
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hvac : ∀ c ∈ [cEqMu u x y], CGB2Proof (cI c (cQ w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact gb2_cVacQuant w _ (cPureMem_cEqMu u x y) (cUsesVar_cEqMu_false hwu hwx hwy)
  have hq :
    cGB2ProvL [cEqMu u x y] (cQ w (cI (cI (cEqMu u w y) (cM t w)) (cI (cEqMu u w x) (cM t w)))) :=
    cGB2ProvL_gen_vac w hvac (cGB2ProvL_imp_elim (L := []) hb)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  have hqx : cGB2ProvL [cQ w (cI (cEqMu u w y) (cM t w)), cMemW w u x t, cEqMu u x y]
      (cQ w (cI (cEqMu u w x) (cM t w))) :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 (cI (cEqMu u w y) (cM t w)) w
      (cI (cEqMu u w x) (cM t w)))) (cGB2ProvL_head _ _)) (cGB2ProvL_tail (cGB2ProvL_tail hq))
  exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) hqx

/-- `x ≡ y → (mem(s, x) → mem(s, y))` (any `s`). -/
theorem t_memW_cong_t (w u x y s : Nat) (hwu : w ≠ u) (hwx : w ≠ x) (hwy : w ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) :
    CGB2Proof (cI (cEqMu u x y) (cI (cMemW w u s x) (cMemW w u s y))) := by
  have hm : CGB2Proof (cI (cEqMu u x y) (cI (cM y w) (cM x w))) :=
    gb2_cComp (t_eqm_RF u x y w hux huy hwx hwy) (gb2_cContraN (cM x w) (cM y w))
  have hb :
    CGB2Proof (cI (cEqMu u x y) (cI (cI (cEqMu u w s) (cM y w)) (cI (cEqMu u w s) (cM x w)))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hm)
        (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) (cGB2ProvL_head _ _))
  have hvac : ∀ c ∈ [cEqMu u x y], CGB2Proof (cI c (cQ w c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact gb2_cVacQuant w _ (cPureMem_cEqMu u x y) (cUsesVar_cEqMu_false hwu hwx hwy)
  have hq :
    cGB2ProvL [cEqMu u x y] (cQ w (cI (cI (cEqMu u w s) (cM y w)) (cI (cEqMu u w s) (cM x w)))) :=
    cGB2ProvL_gen_vac w hvac (cGB2ProvL_imp_elim (L := []) hb)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  have hqx : cGB2ProvL [cQ w (cI (cEqMu u w s) (cM y w)), cMemW w u s x, cEqMu u x y]
      (cQ w (cI (cEqMu u w s) (cM x w))) :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 (cI (cEqMu u w s) (cM y w)) w
      (cI (cEqMu u w s) (cM x w)))) (cGB2ProvL_head _ _)) (cGB2ProvL_tail (cGB2ProvL_tail hq))
  exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) hqx

/-- `mem(d, c) → d ∈ c` (plain atom `cMt d c = ¬M'(c, d)`) for `d ≠ c`. -/
theorem t_memW_to_mt (w u d c : Nat) (hdc : d ≠ c) (hwu : w ≠ u) (hwd : w ≠ d) (hwc : w ≠ c)
    (hud : u ≠ d) (_huc : u ≠ c) :
    CGB2Proof (cI (cMemW w u d c) (cMt d c)) := by
  -- M'(c,d) → ∀w(w ≡ d → M'(c,w))
  have hb : CGB2Proof (cI (cM c d) (cI (cEqMu u w d) (cM c w))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
    exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cContraN (cM c w) (cM c d)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_LF u w d c (Ne.symm hwu) hud (Ne.symm hwc)
        (Ne.symm hdc)))
        (cGB2ProvL_head _ _))) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hvac : ∀ e ∈ [cM c d], CGB2Proof (cI e (cQ w e)) := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact gb2_cVacQuant w _ (cPureMem_cM c d)
      (by rw [cUsesVar_cM, natEq_false_of_ne hwc, natEq_false_of_ne hwd]; rfl)
  have hq : CGB2Proof (cI (cM c d) (cQ w (cI (cEqMu u w d) (cM c w)))) :=
    cGB2ProvL_imp_intro (cGB2ProvL_gen_vac w hvac (cGB2ProvL_imp_elim (L := []) hb))
  -- contrapose: ¬Q_w(...) → ¬M'(c,d)
  exact gb2_cNegCongr hq

/-- `d ∈ c → mem(d, c)` for `d ≠ c` (uses `cEqMu`-existence). -/
theorem t_mt_to_memW (w u d c : Nat) (hdc : d ≠ c) (hwu : w ≠ u) (hwd : w ≠ d) (hwc : w ≠ c)
    (hud : u ≠ d) (_huc : u ≠ c) :
    CGB2Proof (cI (cMt d c) (cMemW w u d c)) := by
  let w0 := max (max w u) (max d c) + 1
  -- (w ≡ d → M'(c,w)) → (¬M'(c,d) → ¬(d ≡ w))
  have hb : CGB2Proof (cI (cI (cEqMu u w d) (cM c w)) (cI (cMt d c) (cI (cEqMu u d w) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    -- context [d ≡ w, ¬M'(c,d), (w ≡ d → M'(c,w))]
    have hwd' : cGB2ProvL [cEqMu u d w, cMt d c, cI (cEqMu u w d) (cM c w)] (cEqMu u w d) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_symm u d w)) (cGB2ProvL_head _ _)
    have hmw :=
      cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hwd'
    have hnmw : cGB2ProvL [cEqMu u d w, cMt d c, cI (cEqMu u w d) (cM c w)] (cMt w c) :=
      cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (t_eqm_LF u d w c hud (Ne.symm hwu)
        (Ne.symm hdc)
        (Ne.symm hwc))) (cGB2ProvL_head _ _)) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    exact cGB2ProvL_mp hnmw hmw
  have hvn : CGB2Proof (cI (cMt d c) (cQ w (cMt d c))) :=
    gb2_cVacQuant w _ (cPureMem_cMt d c) (cUsesVar_cMt_false hwd hwc)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  -- context [Q_w(w ≡ d → M'(c,w)), d ∈ c]
  have h1 : cGB2ProvL [cQ w (cI (cEqMu u w d) (cM c w)),
    cMt d c] (cQ w (cI (cMt d c) (cI (cEqMu u d w) cF))) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cRM w _ _ hb)) (cGB2ProvL_head _ _)
  have h2 : cGB2ProvL [cQ w (cI (cEqMu u w d) (cM c w)), cMt d c] (cQ w (cMt d c)) :=
    cGB2ProvL_mp (cGB2ProvL_of_proof hvn) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have h3 :=
    cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 (cMt d c) w (cI (cEqMu u d w) cF)))
    h2) h1
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (t_b7 w0 d w u (Ne.symm hwd) hud (Ne.symm hwu) (by omega)
    (by omega)
    (by omega))) h3

end OpenTuring.ClassicalProof.Named
