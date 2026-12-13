module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.Deduction

/-! Decode the compact four-tag formula numbering in every internal arithmetic
model, including inputs of nonstandard size. The Cantor pairing used here reads
its arguments in the opposite order from the compact source's pairing. -/
@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.CompactSyntax
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal

variable {M : Type} [PAStructure M] [PAModel M]

noncomputable def left (c : PAM M) := (mUnpair (c / 4)).2
noncomputable def right (c : PAM M) := (mUnpair (c / 4)).1
noncomputable def imp (a b : PAM M) := 4 * mPair b a
noncomputable def mem (x y : PAM M) := 4 * mPair y x + 1
noncomputable def all (x p : PAM M) := 4 * mPair x p + 2
noncomputable def eqc (x y : PAM M) := 4 * mPair y x + 3
noncomputable def truth (M : Type) [PAStructure M] [PAModel M] : PAM M := fImpA 0 0

theorem div_four_lt {c : PAM M} (hc : c ≠ 0) : c / 4 < c := by
  let q := c / 4
  by_cases h : q = 0
  · change q < c
    rw [h]
    exact lt_of_le_of_ne (zero_le_pam _) (Ne.symm hc)
  have hp : 0 < q := lt_of_le_of_ne (zero_le_pam _) (Ne.symm h)
  have h1 : q < q + q := by simpa using add_lt_add_left_pam hp q
  have h2 : q + q ≤ 4 * q := ⟨q + q, by ring⟩
  have h3 : 4 * q ≤ c := by
    rw [← div_add_mod_pam c 4]
    exact le_add_right_pam _ _
  exact lt_of_lt_of_le h1 (h2.trans h3)

theorem children_lt {c : PAM M} (h : c ≠ 0) : left c < c ∧ right c < c := by
  let p := mUnpair (c / 4)
  have bound : mPair p.1 p.2 < c := (mPair_mUnpair (c / 4)).symm ▸ div_four_lt h
  exact ⟨lt_of_le_of_lt (le_mPair_right _ _) bound,
    lt_of_le_of_lt (le_mPair_left _ _) bound⟩

noncomputable def build (tag x y p q : PAM M) : PAM M :=
  if tag = 0 then fImpA p q else if tag = 1 then
    if x = 0 ∧ y = 0 then fBotA M else fMemA x y
  else if tag = 2 then fAllA y p else fEqA x y

def Step (L : PAM M → PAM M → PAM M → Prop) (c _arg r : PAM M) : Prop :=
  (c = 0 ∧ r = truth M) ∨ (c ≠ 0 ∧ ∃ p q : PAM M,
    L (left c) 0 p ∧ L (right c) 0 q ∧ r = build (c % 4) (left c) (right c) p q)

theorem mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c a r : PAM M}
    (h : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r') (hr : Step L₁ c a r) :
    Step L₂ c a r := by
  rcases hr with hz | ⟨hc, p, q, hp, hq, hr⟩
  · exact Or.inl hz
  · exact Or.inr ⟨hc, p, q, h _ _ _ (children_lt hc).1 hp,
      h _ _ _ (children_lt hc).2 hq, hr⟩

theorem det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c a r s : PAM M}
    (h : ∀ c' a' r' s', c' < c → L₁ c' a' r' → L₂ c' a' s' → r' = s')
    (hr : Step L₁ c a r) (hs : Step L₂ c a s) : r = s := by
  rcases hr with ⟨h0, rfl⟩ | ⟨hc, p, q, hp, hq, rfl⟩ <;>
    rcases hs with ⟨h0', rfl⟩ | ⟨hc', p', q', hp', hq', rfl⟩
  · rfl
  · contradiction
  · contradiction
  · rw [h _ _ _ _ (children_lt hc).1 hp hp', h _ _ _ _ (children_lt hc).2 hq hq']

theorem paFun_build {k : Nat} {a b c p q : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k a) (hb : PAFunN k b) (hc : PAFunN k c)
    (hp : PAFunN k p) (hq : PAFunN k q) :
    PAFunN k (fun v => build (a v) (b v) (c v) (p v) (q v)) :=
  paFun_ite (paDef_eq ha (paFun_const 0)) (paFun_fImpA hp hq)
    (paFun_ite (paDef_eq ha (paFun_const 1))
      (paFun_ite (paDef_and (paDef_eq hb (paFun_const 0)) (paDef_eq hc (paFun_const 0)))
        (paFun_const 0) (paFun_fMemA hb hc))
      (paFun_ite (paDef_eq ha (paFun_const 2)) (paFun_fAllA hc hp) (paFun_fEqA hb hc)))

noncomputable def specification (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := Step
  mono := mono
  det := det
  def3 := by
    let fe := fun xs : Fin 3 → PAM M => mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfr := paFun_entryRes hfe
    have hl := paFun_mUnpair_snd (paFun_div hfc (paFun_const 4))
    have hr := paFun_mUnpair_fst (paFun_div hfc (paFun_const 4))
    have htag := paFun_mod hfc (paFun_const 4)
    have h0 := paDef_eq hfc (paFun_const 0)
    have hb := paDef_eq hfr (paFun_const (truth M))
    have h₁ := paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj (M := M) (0 : Fin 3))))
      (paFun_weaken (paFun_weaken (paFun_proj 1))) (paFun_weaken (paFun_weaken (paFun_proj 2)))
      (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hl))
      (paFun_const 0) (paFun_proj (Fin.last 3).castSucc)
    have h₂ := paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj (M := M) (0 : Fin 3))))
      (paFun_weaken (paFun_weaken (paFun_proj 1))) (paFun_weaken (paFun_weaken (paFun_proj 2)))
      (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hr))
      (paFun_const 0) (paFun_proj (Fin.last 4))
    have h₃ := paDef_eq (paFun_weaken (paFun_weaken hfr))
      (paFun_build (paFun_weaken (paFun_weaken htag)) (paFun_weaken (paFun_weaken hl))
        (paFun_weaken (paFun_weaken hr)) (paFun_proj (Fin.last 3).castSucc)
        (paFun_proj (Fin.last 4)))
    exact paDef_or (paDef_and h0 hb) (paDef_and (paDef_not h0)
      (paDef_ex (paDef_ex (paDef_and h₁ (paDef_and h₂ h₃)))))
  step_ex c arg ih := by
    by_cases hz : c = 0
    · obtain ⟨n, a, b, r, ht, hb, _⟩ := treeTrace_singleton (Step := Step) mono c arg (truth M)
        (Or.inl ⟨hz, rfl⟩)
      exact ⟨n, a, b, r, ht, hb⟩
    · obtain ⟨n₁,a₁,b₁,p,ht₁,hp⟩ := ih (left c) (children_lt hz).1 0
      obtain ⟨n₂,a₂,b₂,q,ht₂,hq⟩ := ih (right c) (children_lt hz).2 0
      obtain ⟨n,a,b,r,ht,hb,_⟩ := treeTrace_extend2 (Step := Step) mono ht₁ hp ht₂ hq c arg
        (build (c % 4) (left c) (right c) p q) (children_lt hz).1 (children_lt hz).2
        (fun _ lp lq => Or.inr ⟨hz, p, q, lp, lq, rfl⟩)
      exact ⟨n,a,b,r,ht,hb⟩

noncomputable def decode (c : PAM M) : PAM M := (specification M).eval c 0

theorem paFun_decode {k : Nat} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs => decode (f xs)) := (specification M).paFun_app hf (paFun_const 0)

@[simp] theorem decode_zero : decode (0 : PAM M) = truth M := by
  rcases (specification M).spec 0 0 with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact (h rfl).elim

theorem decode_nonzero {c : PAM M} (hc : c ≠ 0) : decode c =
    build (c % 4) (left c) (right c) (decode (left c)) (decode (right c)) := by
  rcases (specification M).spec c 0 with ⟨h, _⟩ | ⟨_, _, _, hp, hq, h⟩
  · exact (hc h).elim
  · rw [← hp.2, ← hq.2] at h
    exact h

private theorem parts (p q : PAM M) (t : Nat) (ht : t < 4) :
    let c := 4 * mPair q p + t
    c % 4 = t ∧ left c = p ∧ right c = q := by
  obtain ⟨hd, hm⟩ := (div_mod_eq_iff (a := 4 * mPair q p + (t : PAM M))
    (q := mPair q p) (natCast_lt_iff.mpr ht)).mpr rfl
  simp only [Nat.cast_ofNat] at hd hm
  dsimp only
  exact ⟨hm, by simp [left, hd, mUnpair_mPair], by simp [right, hd, mUnpair_mPair]⟩

private theorem positive_tag (p : PAM M) (t : Nat) (h : 0 < t) :
    4 * p + (t : PAM M) ≠ 0 := by
  have hz : (0 : PAM M) < (t : PAM M) := natCast_lt_iff.mpr h
  exact ne_of_gt (lt_of_lt_of_le hz (by
    rw [add_comm]
    exact le_add_right_pam _ _))

theorem decode_imp (p q : PAM M) (hc : imp p q ≠ 0) :
    decode (imp p q) = fImpA (decode p) (decode q) := by
  have h := parts p q 0 (by decide)
  simp only [Nat.cast_zero, add_zero] at h
  rw [decode_nonzero hc]
  simp [imp, h.1, h.2.1, h.2.2, build]

theorem imp_eq_zero_iff (p q : PAM M) : imp p q = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have hb : mPair q p ≤ imp p q := ⟨3 * mPair q p, by dsimp [imp]; ring⟩
    rw [h] at hb
    exact ⟨le_zero_iff_pam.mp ((le_mPair_right q p).trans hb),
      le_zero_iff_pam.mp ((le_mPair_left q p).trans hb)⟩
  · rintro ⟨rfl, rfl⟩
    simp [imp]

theorem decode_mem (x y : PAM M) :
    decode (mem x y) = if x = 0 ∧ y = 0 then fBotA M else fMemA x y := by
  have h := parts x y 1 (by decide)
  simp only [Nat.cast_one] at h
  have hc : mem x y ≠ 0 := by simpa [mem] using positive_tag (mPair y x) 1 (by decide)
  rw [decode_nonzero hc]
  have h10 : (1 : PAM M) ≠ 0 := by
    simpa only [Nat.cast_one, Nat.cast_zero] using
      (fun h : ((1 : Nat) : PAM M) = ((0 : Nat) : PAM M) => (by decide : 1 ≠ 0) (natCast_inj_pam.mp h))
  simp [mem, h.1, h.2.1, h.2.2, build, h10]

@[simp] theorem decode_one : decode (1 : PAM M) = fBotA M := by
  simpa [mem] using decode_mem (0 : PAM M) 0

theorem decode_all (x p : PAM M) :
    decode (all x p) = fAllA x (decode p) := by
  have h := parts p x 2 (by decide)
  simp only [Nat.cast_ofNat] at h
  have hc : all x p ≠ 0 := positive_tag _ 2 (by decide)
  rw [decode_nonzero hc]
  have h20 : (2 : PAM M) ≠ 0 := by
    simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
      (fun h : ((2 : Nat) : PAM M) = ((0 : Nat) : PAM M) => (by decide : 2 ≠ 0) (natCast_inj_pam.mp h))
  have h21 : (2 : PAM M) ≠ 1 := by
    simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
      (fun h : ((2 : Nat) : PAM M) = ((1 : Nat) : PAM M) => (by decide : 2 ≠ 1) (natCast_inj_pam.mp h))
  simp [all, h.1, h.2.1, h.2.2, build, h20, h21]

theorem decode_eqc (x y : PAM M) :
    decode (eqc x y) = fEqA x y := by
  have h := parts x y 3 (by decide)
  simp only [Nat.cast_ofNat] at h
  have hc : eqc x y ≠ 0 := positive_tag _ 3 (by decide)
  rw [decode_nonzero hc]
  have h30 : (3 : PAM M) ≠ 0 := by
    simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
      (fun h : ((3 : Nat) : PAM M) = ((0 : Nat) : PAM M) => (by decide : 3 ≠ 0) (natCast_inj_pam.mp h))
  have h31 : (3 : PAM M) ≠ 1 := by
    simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
      (fun h : ((3 : Nat) : PAM M) = ((1 : Nat) : PAM M) => (by decide : 3 ≠ 1) (natCast_inj_pam.mp h))
  have h32 : (3 : PAM M) ≠ 2 := by
    simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
      (fun h : ((3 : Nat) : PAM M) = ((2 : Nat) : PAM M) => (by decide : 3 ≠ 2) (natCast_inj_pam.mp h))
  simp [eqc, h.1, h.2.1, h.2.2, build, h30, h31, h32]

theorem fresh_decode_le (c : PAM M) : freshVarA (decode c) ≤ c := by
  refine strong_ind1 (P := fun x => freshVarA (decode x) ≤ x)
    (paDef_le (paFun_freshVarA (paFun_decode (paFun_proj 0))) (paFun_proj 0)) ?_ c
  intro x ih
  by_cases hz : x = 0
  · subst x; simp [truth]
  have hl := (children_lt hz).1
  have hr := (children_lt hz).2
  have hl' : left x + 1 ≤ x := by obtain ⟨k,hk⟩ := hl; exact ⟨k,hk⟩
  have hr' : right x + 1 ≤ x := by obtain ⟨k,hk⟩ := hr; exact ⟨k,hk⟩
  have hpl := (ih _ hl).trans hl.le
  have hpr := (ih _ hr).trans hr.le
  rw [decode_nonzero hz]
  unfold build
  split_ifs <;> simp [fBotA, hpl, hpr, hl', hr', zero_le_pam]

end OpenTuring.Theory.ZF.ORear.SevenHead.CompactSyntax
