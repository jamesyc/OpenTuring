module
public import OpenTuring.Calculus.SevenHead.Generic.Logic

/-! Transport a universal comparison between membership tests to a new
label. Based on the argument of HilbertTemplates.tA_qf_elim_core. The
extra witness quantifier in the hull is retained throughout the proof.
Here mem denotes nonmembership and eq denotes inequality. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2
open OpenTuring.Calculus.SevenHead.Generic
open Logic

variable {X : Type*}

/-- Pointwise transport only. No invariance of inequality is required. -/
structure Comparison (S : Logic X) : Prop where
  witness (u w) : S.Prov (S.neg (S.all u (S.eq w u)))
  vac (u x y) : u ≠ x → u ≠ y → S.Prov (S.imp (S.mem x y) (S.all u (S.mem x y)))
  left (u w t) : S.Prov (S.imp (S.neg (S.eq w u)) (S.imp (S.mem u t) (S.mem w t)))
  right (u w t) : S.Prov (S.imp (S.neg (S.eq w u)) (S.imp (S.mem t u) (S.mem t w)))

namespace Comparison
variable {S : Logic X} (C : Comparison S)
local infixr:60 " ⟹ " => S.imp
local notation "Q" => S.all
local notation "N" => S.neg
local notation "M" => S.mem

/-- A unary test covariant in the witness, such as positive membership
in a fixed set or containment of a fixed element. -/
structure Test (S : Logic X) (P : X → X) (t : X) : Prop where
  vac (u x) : u ≠ x → u ≠ t → S.Prov (S.imp (P x) (S.all u (P x)))
  move (u w) : S.Prov (S.imp (S.neg (S.eq w u)) (S.imp (P w) (P u)))

include C

theorem element (t : X) : Test S (fun x => N (M x t)) t where
  vac u x ux ut := S.negationVacuity u _ (C.vac u x t ux ut)
  move u w := ((Ctx.mp .head (.thm (C.left u w t))).mp
    (.thm (S.contraposition _ _))).deduction.empty

theorem container (t : X) : Test S (fun x => N (M t x)) t where
  vac u x ux ut := S.negationVacuity u _ (C.vac u t x ut ux)
  move u w := ((Ctx.mp .head (.thm (C.right u w t))).mp
    (.thm (S.contraposition _ _))).deduction.empty

omit C in
/-- Instantiate a one-directional comparison at a single test site.
The site need not itself be an admissible quantifier. -/
theorem project {u q b e a m : X}
    (witness : S.Prov (N (Q u e)))
    (move : S.Prov (N e ⟹ a ⟹ q)) (out : S.Prov (N e ⟹ b ⟹ m))
    (stableA : S.Prov (a ⟹ Q u a)) (stableM : S.Prov (m ⟹ Q u m)) :
    S.Prov (Q u (q ⟹ b) ⟹ a ⟹ m) := by
  let H := Q u (q ⟹ b)
  have step : S.Ctx [N e, a, q ⟹ b] m :=
    .mp (.mp (.mp (Ctx.head.up _) (.mp .head (.thm move))) ((Ctx.head.up _).up _))
      (.mp .head (.thm out))
  have pq : S.Ctx [a, H] (Q u a) := .mp .head (.thm stableA)
  have both : S.Ctx [a, H] (Q u (N e ⟹ m)) :=
    pq.forallMp u ((Ctx.head.up _).forallMp u (.thm (S.gen u step.deduction.deduction.deduction.empty)))
  have existsEq : S.Ctx [a, H] (S.ex u (N e)) := by
    have no : S.Ctx [Q u (N (N e)), a, H] (Q u e) :=
      .mp .head (.thm (S.liftImp u (S.dne _)))
    exact (no.mp (.thm witness)).deduction
  exact (Ctx.existsElim u stableM both existsEq).deduction.deduction.empty

private theorem rename {P : X → X} {t u w p : X} (test : Test S P t)
    (uw : u ≠ w) (ut : u ≠ t) (wt : w ≠ t) (pu : p ≠ u) (pw : p ≠ w) :
    S.Prov (Q u (P u ⟹ M u p) ⟹ Q w (P w ⟹ M w p)) := by
  have atW := project (C.witness u w) (test.move u w) (C.left u w p)
    (test.vac u w uw ut) (C.vac u w p uw pu.symm)
  have vac := S.universalVacuity w u _ (S.implicationVacuity w _ _
    (test.vac w u uw.symm wt) (C.vac w u p uw.symm pw.symm))
  exact ((Ctx.mp .head (.thm atW)).generalize w fun _ e => by
    rcases List.mem_singleton.mp e with rfl
    exact vac).deduction.empty

omit C in
def counterexample (S : Logic X) (w a b : X) := S.and (S.imp w w) (S.and a (S.neg b))

omit C in
def coverage (S : Logic X) (p u : X) :=
  S.all u (S.imp p (S.neg (S.all u (S.imp p (S.mem u p)))))

omit C in
def closure (S : Logic X) (p u w sub : X) :=
  S.all u (S.imp (S.all w (S.imp p (S.neg (S.all w (S.imp sub (coverage S p u)))))) (S.mem u p))

omit C in
/-- Refute a counterexample using any stable separator. If closure
forces the separator, it suffices to exclude each bad point from the
hull under that separator. No witness copying is needed here. -/
theorem exclude {u c p m v r h : X}
    (gate : S.Prov (N (Q c (Q u (Q u (p ⟹ N (Q u (p ⟹ m))) ⟹ N v)))))
    (pc : S.Prov (p ⟹ Q c p)) (hc : S.Prov (h ⟹ Q c h))
    (ru : S.Prov (r ⟹ Q u r))
    (close : S.Prov (v ⟹ r)) (excluded : S.Ctx [r,h] (Q u (p ⟹ m))) :
    S.Prov (h ⟹ N p) := by
  let U := Q u (p ⟹ N (Q u (p ⟹ m)))
  have yes : S.Ctx [r,p,h] (Q u (U ⟹ N v)) := by
    have hit : S.Ctx [r,p,h] (Q u (p ⟹ m)) := excluded.cut fun _ he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact .head
      · exact .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    have fail : S.Ctx [p ⟹ N (Q u (p ⟹ m)),r,p,h] S.bot :=
      .mp (hit.up _) (.mp ((Ctx.head.up _).up _) .head)
    have miss : S.Ctx [r,p,h] (Q u (N U)) := fail.deduction.forallNotAll_of_refuted u
    have flip : S.Ctx [U,N U] S.bot := .mp .head (Ctx.head.up _)
    exact miss.mp (.thm (S.liftImp u (flip.explosion (N v)).deduction.deduction.empty))
  have no : S.Ctx [N r,p,h] (Q u (U ⟹ N v)) := by
    have miss : S.Ctx [N r,p,h] (Q u (N r)) := .mp .head (.thm (S.negationVacuity u _ ru))
    have step : S.Ctx [N r] (N v) := .mp .head (.thm (S.mp close (S.contraposition _ _)))
    exact miss.mp (.thm (S.liftImp u (step.lift U).deduction.empty))
  have blocked := (Ctx.byCases r yes no).generalize c fun _ he => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact pc
    · exact hc
  exact (blocked.mp (.thm gate)).deduction.deduction.empty

/-- A counterexample at u would have a hull. Split on whether the
consequent excludes all hull members at w. Either coverage or closure
then fails throughout the extra quantifier over u. -/
theorem specialize {A B : X → X} {d h w u : X} (a : Test S A d) (b : Test S B h)
    (uw : u ≠ w) (ud : u ≠ d) (uh : u ≠ h) (wd : w ≠ d) (wh : w ≠ h)
    (sub : X) {p : X}
    (eq : p = counterexample S w (A u) (B u))
    (pu : p ≠ u) (pw : p ≠ w) (pd : p ≠ d) (ph : p ≠ h)
    (gate : S.Prov (N (Q p (Q u (coverage S p u ⟹ N (closure S p u w sub)))))) :
    S.Prov (Q w (A w ⟹ B w) ⟹ Q u (A u ⟹ B u)) := by
  let H := Q w (A w ⟹ B w)
  let R := Q w (B w ⟹ M w p)
  let U := coverage S p u
  let V := closure S p u w sub
  have stable (x : X) (xu : x ≠ u) (xd : x ≠ d) (xh : x ≠ h) : S.Prov (p ⟹ Q x p) := by
    rw [eq]
    exact S.andVacuity x _ _ (S.mp (S.gen x (S.identity w)) (S.k _ _))
      (S.andVacuity x _ _ (a.vac x u xu xd) (S.negationVacuity x _ (b.vac x u xu xh)))
  have uniform (x : X) (xw : x ≠ w) (xd : x ≠ d) (xh : x ≠ h) : S.Prov (H ⟹ Q x H) :=
    S.universalVacuity x w _ (S.implicationVacuity x _ _ (a.vac x w xw xd) (b.vac x w xw xh))
  have introP : S.Ctx [N (B u), A u, H] p := by
    rw [eq]
    exact Ctx.andIntro (.thm (S.identity w)) (Ctx.andIntro (Ctx.head.up _) .head)
  have out : S.Ctx [p] (S.and (A u) (N (B u))) := by
    rw [eq]
    exact Ctx.andRight (Ctx.head (a := counterexample S w (A u) (B u)))
  have toR : S.Prov (V ⟹ R) := by
    let c := Q w (sub ⟹ U)
    have no : S.Ctx [p, B u] S.bot := .mp (Ctx.head.up _) (.mp .head (.thm out.andRight.deduction.empty))
    have step : S.Ctx [B u, Q w (p ⟹ N c) ⟹ M u p] (M u p) := by
      have inside := (no.explosion (N c)).deduction
      have all := inside.generalize w fun _ e => by
        rcases List.mem_singleton.mp e with rfl
        exact b.vac w u uw.symm wh
      exact .mp (.mp .head (.thm all.deduction.empty)) (Ctx.head.up _)
    have first := S.liftImp u step.deduction.deduction.empty
    exact ((Ctx.mp .head (.thm first)).mp (.thm (C.rename b uw uh wh pu pw))).deduction.empty
  have point : S.Ctx [R,H] (Q u (p ⟹ M u p)) := by
    have imp : S.Ctx [B w ⟹ M w p,A w ⟹ B w] (A w ⟹ M w p) := by
      have aw : S.Ctx [A w,B w ⟹ M w p,A w ⟹ B w] (A w) := .head
      exact ((aw.mp ((Ctx.head.up _).up _)).mp (Ctx.head.up _)).deduction
    have hw : S.Ctx [R,H] (Q w (A w ⟹ M w p)) :=
      .forallMp w .head (.forallMp w (Ctx.head.up _)
        (.thm (S.gen w imp.deduction.deduction.empty)))
    have hu := hw.mp (.thm (C.rename a uw.symm wd ud pw pu))
    have get : S.Ctx [p,A u ⟹ M u p] (M u p) := .mp (.mp .head (.thm out.andLeft.deduction.empty)) (Ctx.head.up _)
    exact hu.mp (.thm (S.liftImp u get.deduction.deduction.empty))
  have inv := S.universalVacuity u w _ (S.implicationVacuity u _ _
    (b.vac u w uw uh) (C.vac u w p uw pu.symm))
  have clash := exclude gate (stable _ pu pd ph) (uniform _ pw pd ph) inv toR point
  have hit := introP.mp (.mp (.hyp (by simp)) (.thm clash))
  exact (hit.byContra.deduction.generalize u fun _ e => by
    rcases List.mem_singleton.mp e with rfl
    exact uniform _ uw ud uh).deduction.empty

end Comparison
end OpenTuring.Calculus.CGB2
