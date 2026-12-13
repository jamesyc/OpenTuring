module
public import OpenTuring.Theory.ZF.ORear.SevenHead.Decoding
public import OpenTuring.Theory.ZF.ORear.SevenHead.Line

/-! Each old axiom head compiles to a proof of the decoded formula. The
fixed scratch-variable bound is common to all lines in the input trace. -/
@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.Calibration.Decoding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Theory.ZF.ORear.Internal OpenTuring.Calculus.SevenHead.Generic
variable {M : Type} [PAStructure M] [PAModel M] {V : Type} {ops : Codes V}
variable (D : Decoding M V ops)
local notation "N" => PAM M
local notation "Der" => NDProvA (ZFAxA (M := M))
local notation "T" => D.terms
local notation "H" => D.atom

private theorem below {x K : N} (h : x + 8 ≤ K) : x < K := by
  have h8 : ((0 : Nat) : N) < ((8 : Nat) : N) := natCast_lt_iff.mpr (by decide)
  exact lt_of_lt_of_le (by simpa using add_lt_add_left_pam h8 x) h

private theorem from_empty {K : N} (e : D.Expression K) (h : Der 0 e.normalized) :
    CompactProof.Line K (D.decode e.raw) :=
  ndProvA_weaken_nil _ (ndProvA_impE (ndProvA_iffE2 e.correct) h)

/-- Discharge a domain hypothesis if its variable disappears on decoding. -/
private theorem from_one {K i : N} (e : D.Expression K) (hi : i < K)
    (hb : D.label e.raw ≤ K) (h : Der (fConsA (fWFA K i) 0) e.normalized) :
    CompactProof.Line K (D.decode e.raw) := by
  let S := freeVarsUpToA K (D.decode e.raw)
  let L := fConsA i 0
  have one : ∀ v : N, fListHasA v L = 1 → v = i := by
    intro v hv
    simp only [L, fListHasA_cons, fListHasA_zero, bOrA_eq_one_iff, ne_eq,
      bEqA_zero_iff, not_not, not_true_eq_false, or_false] at hv
    exact hv
  apply ndDischargeListA (stagesKitA (M := M)) S _ L
  · intro v hv
    exact one v hv ▸ hi
  · intro v hv hf
    have hvK := (one v hv).symm ▸ hi
    rw [relKA_hasFree hvK _ (le_trans (D.fresh_bound _) hb)] at hf
    exact (fListHasA_freeVarsUpToA_iff _ _ _).mpr ⟨hvK,hf⟩
  · have hp := ndProvA_impE (ndProvA_weaken_nil _ (ndProvA_iffE2 e.correct)) h
    have hm : wfMapA K L = fConsA (fWFA K i) 0 := by simp [L,wfMapA_cons,wfMapA_zero]
    rw [← hm] at hp
    apply ndProvA_weaken _ hp
    intro ψ hψ
    rw [wfMapA_append]
    exact fListHasA_append_left ψ _ _ hψ

private theorem inImpL {u : N} {a b : V} (p : u ≤ D.label a) : u ≤ D.label (ops.imp a b) := le_trans p (D.imp_left _ _)
private theorem inImpR {u : N} {a b : V} (p : u ≤ D.label b) : u ≤ D.label (ops.imp a b) := le_trans p (D.imp_right _ _)
private theorem inAllL {u : N} {a b : V} (p : u ≤ D.label a) : u ≤ D.label (ops.all a b) := le_trans p (D.all_left _ _)
private theorem inAllR {u : N} {a b : V} (p : u ≤ D.label b) : u ≤ D.label (ops.all a b) := le_trans p (D.all_right _ _)
private theorem inEqL {u : N} {a b : V} (p : u ≤ D.label a) : u ≤ D.label (ops.eq a b) := le_trans p (D.eq_left _ _)
private theorem inEqR {u : N} {a b : V} (p : u ≤ D.label b) : u ≤ D.label (ops.eq a b) := le_trans p (D.eq_right _ _)
private theorem inMemL {u : N} {a b : V} (p : u ≤ D.label a) : u ≤ D.label (ops.mem a b) := le_trans p (D.mem_left _ _)
private theorem inMemR {u : N} {a b : V} (p : u ≤ D.label b) : u ≤ D.label (ops.mem a b) := le_trans p (D.mem_right _ _)

local macro "occurs" : tactic => `(tactic|
  solve_by_elim (maxDepth := 9) only [le_refl, inImpL, inImpR, inAllL, inAllR, inEqL, inEqR, inMemL, inMemR])

theorem head1 (K : N) (d h : V) (b : D.label (ops.head1 d h) + 8 ≤ K) :
    CompactProof.Line K (D.decode (ops.head1 d h)) := by
  have hd : D.label d ≤ D.label (ops.head1 d h) := by occurs
  exact D.from_one ((T K).head1 (H K d) (H K h)) (lt_of_le_of_lt hd (below b))
    (le_of_lt (below b)) (CraigHeads.head1 (ndProvA_hyp (ctxMemA_head _ _)))

theorem head2 (K : N) (d a h : V) (b : D.label (ops.head2 d a h) + 8 ≤ K) :
    CompactProof.Line K (D.decode (ops.head2 d a h)) := by
  have hd : D.label d ≤ D.label (ops.head2 d a h) := by occurs
  have ha : D.label a ≤ D.label (ops.head2 d a h) := by occurs
  exact D.from_empty ((T K).head2 (H K d) (H K a) (H K h))
    (CraigHeads.head2 _ _ _ _ (lt_of_le_of_lt hd (below b)) (lt_of_le_of_lt ha (below b)))

theorem head3 (K : N) (h d a : V) (b : D.label (ops.head3 h d a) + 8 ≤ K) :
    CompactProof.Line K (D.decode (ops.head3 h d a)) := by
  have hd : D.label d ≤ D.label (ops.head3 h d a) := by occurs
  have hdK := lt_of_le_of_lt hd (below b)
  exact D.from_one ((T K).head3 (H K h) (H K d) (H K a)) hdK (le_of_lt (below b))
    (CraigHeads.head3 (lt_of_le_of_lt (zero_le_pam _) hdK) (ndProvA_hyp (ctxMemA_head _ _)))

theorem head4 (K : N) (h d a : V) (b : D.label (ops.head4 h d a) + 8 ≤ K) :
    CompactProof.Line K (D.decode (ops.head4 h d a)) := by
  have ha : D.label a ≤ D.label (ops.head4 h d a) := by occurs
  have haK := lt_of_le_of_lt ha (below b)
  exact D.from_one ((T K).head4 (H K h) (H K d) (H K a)) haK (le_of_lt (below b))
    (CraigHeads.head4 (lt_of_le_of_lt (zero_le_pam _) haK) (ndProvA_hyp (ctxMemA_head _ _)))

theorem head5 (K : N) (d h : V) (b : D.label (ops.head5 d h) + 8 ≤ K) :
    CompactProof.Line K (D.decode (ops.head5 d h)) := by
  have hd : D.label d ≤ D.label (ops.head5 d h) := by occurs
  have hh : D.label h ≤ D.label (ops.head5 d h) := by occurs
  have hhK := lt_of_le_of_lt hh (below b)
  exact D.from_one ((T K).head5 (H K d) (H K h)) hhK (le_of_lt (below b))
    (CraigHeads.head5 (lt_of_le_of_lt hd (below b)) hhK (ndProvA_hyp (ctxMemA_head _ _)))

theorem head6 (K : N) (d a h : V) :
    CompactProof.Line K (D.decode (ops.head6 d a h)) :=
  D.from_empty ((T K).head6 (H K d) (H K a) (H K h)) (CraigHeads.head6 _ _ _ _)

theorem rho8 (K : N) (d a h u : V) :
    CompactProof.Line K (D.decode (ops.rho8 d a h u)) :=
  D.from_empty ((T K).rho8 (H K d) (H K a) (H K h) (H K u)) (CraigHeads.rho8 _ _ _ _ _)

set_option maxRecDepth 5000 in
theorem gate (K : N) (h d a : V) (had : D.label a ≠ D.label d) (hah : D.label a ≠ D.label h)
    (b : D.label (ops.bundle h d a) + 8 ≤ K) : CompactProof.Line K (D.decode (ops.bundle h d a)) := by
  have ah : D.label a ≤ D.label (ops.bundle h d a) := by occurs
  have dh : D.label d ≤ D.label (ops.bundle h d a) := by occurs
  have hh : D.label h ≤ D.label (ops.bundle h d a) := by occurs
  have mx := max_le ah (max_le dh hh)
  have margin : max (D.label a) (max (D.label d) (D.label h)) + 8 ≤ K :=
    le_trans (add_le_add_pam mx le_rfl) b
  let p := relKA K (D.decode a)
  have fresh (v : N) (av : D.label a ≤ v) (vk : v < K) : hasFreeA v p = 0 := by
    rw [show p = relKA K (D.decode a) from rfl, relKA_hasFree vk _
      (le_trans (D.fresh_bound _) (le_trans ah (le_of_lt (below b))))]
    exact hasFreeA_eq_zero_of_ge (le_trans (D.fresh_bound _) av)
  have he : hasFreeA (D.label a) (fEqA (D.label h) (D.label d)) = 0 := by
    simp [hasFreeA_eq, bOrA, bEqA, hah, had]
  have hm : hasFreeA (D.label a) (CraigHeads.memCode (D.label h) (D.label d)) = 0 := by
    unfold CraigHeads.memCode
    split <;> simp [hasFreeA_mem, bOrA, bEqA, hah, had]
  have distinct (x y : N) (hne : x ≠ y) : CraigHeads.memCode x y = fMemA x y := by
    unfold CraigHeads.memCode
    split
    · rename_i hxy
      exact False.elim (hne (hxy.1.trans hxy.2.symm))
    · rfl
  apply D.from_one ((T K).bundle (H K h) (H K d) (H K a)) (lt_of_le_of_lt hh (below b)) (le_of_lt (below b))
  change Der _ (fNegA (fImpA _ (fImpA _ (Hull.qall K _ (fImpA _ (fNegA _))))))
  simpa only [Codes.bundle, Codes.qGate, Codes.gateBody, Codes.neg, Codes.eqVac, Codes.memVac,
    Codes.hullClosed, Codes.witnessesCovered, Codes.matrixOnMembers, terms, atom,
    Hull.core, Hull.covered, Hull.closed, gTmplSubA, Hull.qall, fNegA, p,
    distinct _ _ had, distinct _ _ hah, distinct _ _ had.symm] using
    Hull.gate K (D.label a) (D.label d) (D.label h) p _ _ had hah margin fresh he hm

end OpenTuring.Theory.ZF.ORear.SevenHead.Calibration.Decoding
