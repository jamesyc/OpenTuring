module
public import OpenTuring.Calculus.SevenHead.Generic.System
@[expose] public section
/-! # Backward membership transport

For a membership test P at label a, use the matrix `a = b → P`. If a
hull for this matrix contains a counterexample, forward transport puts b in
the hull. Closure then contradicts the corresponding positive test at b.
If the matrix holds on the hull's members, head 1 lets a counterexample
refute coverage.
-/
namespace OpenTuring.Calculus.SevenHead.Generic

universe u

namespace Codes
variable {X : Type u} (K : Codes X)

/-- The defined equality, binding `z`. -/
def ceq (z a b : X) : X :=
  K.and (K.all z (K.iff (K.mem z a) (K.mem z b))) (K.all z (K.iff (K.mem a z) (K.mem b z)))

/-- The negative matrix for transporting an atomic membership formula. -/
def membershipMatrix (a b atom : X) : X := K.imp (K.eq a b) atom

end Codes

namespace Sys
variable {X : Type u} (S : Sys X)
open Logic

theorem notQGate (a b c : X) (hca : c ≠ a) (hcb : c ≠ b) :
    S.Prov (S.neg (S.qGate a b c)) := by
  have gate : S.toLogic.Ctx [] (S.bundle a b c) := .thm (S.gate a b c hca hcb)
  have supply : S.toLogic.Ctx [S.qGate a b c]
      (S.imp (S.eqVac a b c) (S.imp (S.memVac a b c) (S.qGate a b c))) :=
    (Ctx.head.lift _).lift _
  exact (Ctx.mp supply (gate.up _)).deduction.empty

/-- Closure refutes the matrix at each member when the source label is vacuous. -/
private theorem hullClosed_excludesMatrix (target source matrix : X)
    (vac : S.Prov (S.imp matrix (S.all source matrix))) :
    S.Prov (S.imp (S.hullClosed matrix target source)
      (S.all target (S.imp (S.mem target matrix) (S.neg matrix)))) := by
  let subset := S.all matrix (S.imp (S.mem matrix source) (S.mem matrix target))
  let covered := S.all source (S.imp subset (S.witnessesCovered matrix target))
  let member := S.mem target matrix
  let closureAtTarget := S.imp (S.all source (S.imp covered matrix)) (S.neg member)
  have fromMatrix : S.Prov (S.imp matrix (S.all source (S.imp covered matrix))) := by
    have conditional := (Ctx.head : S.toLogic.Ctx [matrix] matrix).lift covered
    exact (conditional.generalize source fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact vac).deduction.empty
  change S.Prov (S.imp (S.all target closureAtTarget) (S.all target (S.imp member (S.neg matrix))))
  apply S.toLogic.liftImp target
  let Γ := [matrix, member, closureAtTarget]
  have present : S.toLogic.Ctx Γ member := .hyp (by simp [Γ])
  have closed : S.toLogic.Ctx Γ closureAtTarget := .hyp (by simp [Γ])
  have premise : S.toLogic.Ctx Γ (S.all source (S.imp covered matrix)) :=
    Ctx.head.mp (.thm fromMatrix)
  exact (present.mp (premise.mp closed)).deduction.deduction.deduction.empty

/-- A hull omitting the matrix on all its members cannot contain `b` when `Q` holds. -/
private theorem hullMember_refutesClosure (a b β P Q A : X)
    (matrixOnP : S.Prov (S.imp P A))
    (samePosition : S.Prov (S.imp (S.eq b a) (S.imp Q P)))
    (holdQ : S.Prov (S.imp Q (S.all a Q)))
    (holdA : S.Prov (S.imp A (S.all β A))) (ha : a ≠ b) (hA : A ≠ a) :
    S.Prov (S.imp (S.mem b A) (S.imp Q (S.all a (S.neg (S.hullClosed A a β))))) := by
  let member := S.mem b A
  let closure := S.hullClosed A a β
  have step : S.Prov (S.imp member (S.imp Q (S.imp (S.imp (S.mem a A) (S.neg A))
      (S.imp (S.eq b a) S.bot)))) := by
    let Γ := [S.eq b a, S.imp (S.mem a A) (S.neg A), Q, member]
    have hEq : S.toLogic.Ctx Γ (S.eq b a) := .hyp (by simp [Γ])
    have original : S.toLogic.Ctx Γ (S.mem b A) := .hyp (by simp [Γ, member])
    have hit : S.toLogic.Ctx Γ (S.mem a A) := .mp hEq (.mp original (.thm (S.h3 b A a)))
    have p : S.toLogic.Ctx Γ P :=
      .mp (.hyp (by simp [Γ])) (.mp hEq (.thm samePosition))
    have none : S.toLogic.Ctx Γ (S.imp (S.mem a A) (S.neg A)) := .hyp (by simp [Γ])
    have fail : S.toLogic.Ctx Γ (S.neg A) := .mp hit none
    exact (Ctx.mp (.mp p (.thm matrixOnP)) fail).deduction.deduction.deduction.deduction.empty
  let Γ := [closure, Q, member]
  have hmem : S.toLogic.Ctx Γ (S.all a member) :=
    .mp (.hyp (by simp [Γ, member])) (.thm (S.memVacuity b A a ha hA.symm))
  have hq : S.toLogic.Ctx Γ (S.all a Q) := .mp (.hyp (by simp [Γ])) (.thm holdQ)
  have projection : S.toLogic.Ctx Γ (S.all a (S.imp (S.mem a A) (S.neg A))) :=
    Ctx.head.mp (.thm (S.hullClosed_excludesMatrix a β A holdA))
  have blocked := projection.forallMp a (hq.forallMp a (hmem.forallMp a (.thm (S.gen a step))))
  have clash := Ctx.existsElim a (S.toLogic.botVacuity a) blocked (.thm (S.h5 a b))
  have allNotClosed := clash.deduction.generalize a fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact holdQ
    · exact S.memVacuity b A a ha hA.symm
  exact allNotClosed.deduction.deduction.empty

private theorem notClosedGateBody (a β A : X) (ha : A ≠ a) (hβ : A ≠ β) :
    S.Prov (S.neg (S.all A (S.all a (S.gateBody A a β)))) := by
  let closed := S.all A (S.all a (S.gateBody A a β))
  let gate := S.qGate β a A
  let witness := S.eq a a
  have uniformGate : S.toLogic.Ctx [closed] (S.all a gate) :=
    .mp Ctx.head (.thm (S.h2 A a (S.gateBody A a β)))
  have denied : S.toLogic.Ctx [gate] S.bot := .mp Ctx.head (.thm (S.notQGate β a A hβ ha))
  have deniesWitness := (denied.lift witness).deduction.empty
  have noWitness : S.toLogic.Ctx [closed] (S.all a (S.neg witness)) :=
    .mp uniformGate (.thm (S.toLogic.liftImp a deniesWitness))
  exact (Ctx.mp noWitness (.thm (S.h5 a a))).deduction.empty

/-- Apply the same negative-matrix proof to either argument of membership. -/
private theorem backMembership (a b β P Q : X) (ha : a ≠ b) :
    let A := S.membershipMatrix a b P
    A ≠ a → A ≠ b → A ≠ β →
    S.Prov (S.imp (S.eq b a) (S.imp Q P)) →
    S.Prov (S.imp Q (S.all a Q)) → S.Prov (S.imp A (S.all β A)) →
    S.Prov (S.imp P (S.all A P)) → S.Prov (S.imp Q (S.all A Q)) →
      S.Prov (S.imp (S.eq a b) (S.imp Q P)) := by
  intro A hAa hAb hAβ samePosition holdQ holdA holdPAtHull holdQAtHull
  let Γ := [S.neg P, Q, S.eq a b]
  let member := S.mem b A
  let R := S.witnessesCovered A a
  let K := S.hullClosed A a β
  have body : S.toLogic.Ctx Γ (S.all a (S.gateBody A a β)) := by
    -- Membership of b rules out closure. Its absence rules out coverage.
    apply Ctx.byCases member
    · have closureFailure :=
        S.hullMember_refutesClosure a b β P Q A (S.k P (S.eq a b)) samePosition holdQ holdA ha hAa
      have known : S.toLogic.Ctx (member :: Γ) Q := .hyp (by simp [Γ])
      have impossible : S.toLogic.Ctx (member :: Γ) (S.all a (S.neg K)) :=
        known.mp (Ctx.head.mp (.thm closureFailure))
      exact .mp impossible (.thm (S.toLogic.liftImp a (S.k (S.neg K) R)))
    · have matrixFalse : S.toLogic.Ctx Γ (S.neg A) := by
        have equal : S.toLogic.Ctx (A :: Γ) (S.eq a b) := .hyp (by simp [Γ])
        have missing : S.toLogic.Ctx (A :: Γ) (S.neg P) := .hyp (by simp [Γ])
        exact (Ctx.mp (.mp equal Ctx.head) missing).deduction
      have matrixFromAbsence : S.Prov (S.imp (S.neg member) (S.imp (S.mem a A) A)) := by
        have carries : S.toLogic.Ctx [S.mem a A, S.neg member] (S.imp (S.eq a b) member) :=
          .mp Ctx.head (.thm (S.h3 a A b))
        have distinct : S.toLogic.Ctx [S.mem a A, S.neg member] (S.neg (S.eq a b)) :=
          .mp (Ctx.head.up _) (.mp carries (.thm (S.toLogic.contraposition (S.eq a b) member)))
        have matrix : S.toLogic.Ctx [S.mem a A, S.neg member] A :=
          .mp (.thm (S.toLogic.explosion P)) (.mp distinct (.thm (S.composition (S.eq a b) S.bot P)))
        exact matrix.deduction.deduction.empty
      have vac := S.toLogic.negationVacuity a member (S.memVacuity b A a ha hAa.symm)
      have inside : S.toLogic.Ctx (S.neg member :: Γ) (S.matrixOnMembers A a) :=
        .mp (.mp Ctx.head (.thm vac)) (.thm (S.toLogic.liftImp a matrixFromAbsence))
      let request := S.imp (S.matrixOnMembers A a) A
      have requestFails : S.toLogic.Ctx (S.neg member :: Γ) (S.neg request) := by
        have matrix := Ctx.mp (inside.up request) Ctx.head
        exact (matrix.mp ((matrixFalse.up (S.neg member)).up request)).deduction
      have rejectsCoverage : S.toLogic.Ctx (S.neg member :: Γ) (S.all a (S.neg R)) :=
        Ctx.forallNotAll_of_refuted a requestFails
      have each : S.Prov (S.imp (S.neg R) (S.gateBody A a β)) := by
        have clash : S.toLogic.Ctx [R, S.neg R] S.bot := .mp Ctx.head (Ctx.head.up _)
        exact (clash.explosion (S.neg K)).deduction.deduction.empty
      exact .mp rejectsCoverage (.thm (S.toLogic.liftImp a each))
  have closed := body.generalize A fun p hp => by
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact S.toLogic.negationVacuity A P holdPAtHull
    · exact holdQAtHull
    · exact S.eqVacuity a b A hAa hAb
  exact (Ctx.byContra (.mp closed (.thm (S.notClosedGateBody a β A hAa hAβ)))).deduction.deduction.empty

theorem backIn (a b w β : X) (hab : a ≠ b) (haw : a ≠ w) :
    let matrix := S.membershipMatrix a b (S.mem w a)
    matrix ≠ a → matrix ≠ b → matrix ≠ w → matrix ≠ β →
    β ≠ a → β ≠ b → β ≠ w →
      S.Prov (S.imp (S.eq a b) (S.imp (S.mem w b) (S.mem w a))) := by
  intro matrix hca hcb hcw hcβ hβa hβb hβw
  exact S.backMembership a b β (S.mem w a) (S.mem w b) hab hca hcb hcβ
    (S.h4 b a w) (S.memVacuity w b a haw hab)
    (S.toLogic.implicationVacuity β _ _ (S.eqVacuity a b β hβa hβb)
      (S.memVacuity w a β hβw hβa))
    (S.memVacuity w a _ hcw hca) (S.memVacuity w b _ hcw hcb)

theorem backOut (a b w β : X) (hab : a ≠ b) (haw : a ≠ w) :
    let matrix := S.membershipMatrix a b (S.mem a w)
    matrix ≠ a → matrix ≠ b → matrix ≠ w → matrix ≠ β →
    β ≠ a → β ≠ b → β ≠ w →
      S.Prov (S.imp (S.eq a b) (S.imp (S.mem b w) (S.mem a w))) := by
  intro matrix hca hcb hcw hcβ hβa hβb hβw
  exact S.backMembership a b β (S.mem a w) (S.mem b w) hab hca hcb hcβ
    (S.mp (S.h3 b w a) (S.exchange (S.mem b w) (S.eq b a) (S.mem a w)))
    (S.memVacuity b w a hab haw)
    (S.toLogic.implicationVacuity β _ _ (S.eqVacuity a b β hβa hβb)
      (S.memVacuity a w β hβa hβw))
    (S.memVacuity a w _ hca hcw) (S.memVacuity b w _ hcb hcw)

/-! ## The defined equality -/

end Sys

namespace Logic
variable {X : Type u} (S : Logic X)

/-- Membership transport in both positions turns a primitive equality proof
into extensional equality. The binder must be vacuous in the premise. -/
theorem ceq_of_membership {z a b hypothesis : X}
    (fresh : S.Prov (S.imp hypothesis (S.all z hypothesis)))
    (inForward : S.Prov (S.imp hypothesis (S.imp (S.mem z a) (S.mem z b))))
    (inBack : S.Prov (S.imp hypothesis (S.imp (S.mem z b) (S.mem z a))))
    (outForward : S.Prov (S.imp hypothesis (S.imp (S.mem a z) (S.mem b z))))
    (outBack : S.Prov (S.imp hypothesis (S.imp (S.mem b z) (S.mem a z)))) :
    S.Prov (S.imp hypothesis (S.ceq z a b)) := by
  have vac h (hh : h ∈ [hypothesis]) : S.Prov (S.imp h (S.all z h)) :=
    List.mem_singleton.mp hh ▸ fresh
  have equiv {p q} (f : S.Prov (S.imp hypothesis (S.imp p q)))
      (r : S.Prov (S.imp hypothesis (S.imp q p))) : S.Ctx [hypothesis] (S.iff p q) :=
    Ctx.iffIntro (.mp Ctx.head (.mp (Ctx.head.up _) (.thm f)))
      (.mp Ctx.head (.mp (Ctx.head.up _) (.thm r)))
  exact (Ctx.andIntro ((equiv inForward inBack).generalize z vac)
    ((equiv outForward outBack).generalize z vac)).deduction.empty

/-- The defined equality is symmetric. -/
theorem ceq_symm (z a b : X) : S.Prov (S.imp (S.ceq z a b) (S.ceq z b a)) := by
  have sw : ∀ p q : X, S.Prov (S.imp (S.all z (S.iff p q)) (S.all z (S.iff q p))) := fun p q =>
    S.liftImp z (Ctx.iffSymm (S := S) (Γ := [S.iff p q]) Ctx.head).deduction.empty
  have c : S.Ctx [S.ceq z a b] (S.ceq z b a) :=
    Ctx.andIntro (.mp Ctx.head.andLeft (.thm (sw _ _))) (.mp Ctx.head.andRight (.thm (sw _ _)))
  exact c.deduction.empty

/-- The defined equality is transitive. -/
theorem ceq_trans (z a b d : X) :
    S.Prov (S.imp (S.ceq z a b) (S.imp (S.ceq z b d) (S.ceq z a d))) := by
  have tr : ∀ p q r : X, S.Prov (S.imp (S.all z (S.iff p q))
      (S.imp (S.all z (S.iff q r)) (S.all z (S.iff p r)))) := fun p q r => by
    have t : S.Prov (S.imp (S.iff p q) (S.imp (S.iff q r) (S.iff p r))) :=
      (Ctx.iffTrans (S := S) (Γ := [S.iff q r, S.iff p q]) (Ctx.head.up _) Ctx.head
        |>.deduction.deduction.empty)
    have c : S.Ctx [S.all z (S.iff q r), S.all z (S.iff p q)] (S.all z (S.iff p r)) :=
      Ctx.forallMp z Ctx.head (Ctx.forallMp z (Ctx.head.up _) (.thm (S.gen z t)))
    exact c.deduction.deduction.empty
  have c : S.Ctx [S.ceq z b d, S.ceq z a b] (S.ceq z a d) :=
    Ctx.andIntro (.mp (Ctx.head.andLeft) (.mp (Ctx.head.up _).andLeft (.thm (tr _ _ _))))
      (.mp (Ctx.head.andRight) (.mp (Ctx.head.up _).andRight (.thm (tr _ _ _))))
  exact c.deduction.deduction.empty

/-- The defined equality is vacuous in labels other than its arguments and `z`. -/
theorem ceq_vac (memVac : ∀ a b c : X, c ≠ a → c ≠ b → S.Prov (S.imp (S.mem a b) (S.all c (S.mem a b))))
    {z a b c : X} (hz : c ≠ z) (ha : c ≠ a) (hb : c ≠ b) :
    S.Prov (S.imp (S.ceq z a b) (S.all c (S.ceq z a b))) :=
  S.andVacuity c _ _
    (S.universalVacuity c z _ (S.iffVacuity c _ _
      (memVac z a c hz ha) (memVac z b c hz hb)))
    (S.universalVacuity c z _ (S.iffVacuity c _ _
      (memVac a z c ha hz) (memVac b z c hb hz)))

/-- Interpret equality by agreement on membership in both argument positions. -/
def withExtensionalEquality (z : X)
    (witness : ∀ x y : X, x ≠ y → x ≠ z → y ≠ z → S.Prov (S.ex x (S.ceq z y x)))
    (memVac : ∀ a b c : X, c ≠ a → c ≠ b → S.Prov (S.imp (S.mem a b) (S.all c (S.mem a b)))) :
    EqLogic X where
  toLogic := S
  E := S.ceq z
  ok x := x ≠ z
  witness := witness
  eVac _ _ _ ca cb _ _ cz := S.ceq_vac memVac cz ca cb
  memVac := memVac
  eSymm a b _ _ := S.ceq_symm z a b
  eTrans a b d _ _ _ := S.ceq_trans z a b d

end Logic

namespace Sys
variable {X : Type u} (S : Sys X)

/-- Primitive equality implies the defined one, given backward transport. -/
theorem eq_ceq {z a b : X} (hza : z ≠ a) (hzb : z ≠ b)
    (hin : S.Prov (S.imp (S.eq a b) (S.imp (S.mem z b) (S.mem z a))))
    (hout : S.Prov (S.imp (S.eq a b) (S.imp (S.mem b z) (S.mem a z)))) :
    S.Prov (S.imp (S.eq a b) (S.ceq z a b)) :=
  S.toLogic.ceq_of_membership (S.eqVacuity a b z hza hzb) (S.h4 a b z) hin
    (S.mp (S.h3 a z b) (S.exchange _ _ _)) hout

theorem ceq_symm (z a b : X) : S.Prov (S.imp (S.ceq z a b) (S.ceq z b a)) := S.toLogic.ceq_symm z a b
theorem ceq_trans (z a b d : X) : S.Prov (S.imp (S.ceq z a b) (S.imp (S.ceq z b d) (S.ceq z a d))) :=
  S.toLogic.ceq_trans z a b d
theorem ceq_vac {z a b c : X} (hz : c ≠ z) (ha : c ≠ a) (hb : c ≠ b) :
    S.Prov (S.imp (S.ceq z a b) (S.all c (S.ceq z a b))) :=
  S.toLogic.ceq_vac S.memVacuity hz ha hb

/-- The calculus with the defined equality, given backward transport for
distinct labels. -/
def toEqLogic (z : X)
    (hin : ∀ a b w, a ≠ b → a ≠ w → b ≠ w →
      S.Prov (S.imp (S.eq a b) (S.imp (S.mem w b) (S.mem w a))))
    (hout : ∀ a b w, a ≠ b → a ≠ w → b ≠ w →
      S.Prov (S.imp (S.eq a b) (S.imp (S.mem b w) (S.mem a w)))) : EqLogic X :=
  S.toLogic.withExtensionalEquality z (fun x y hxy hx hy => by
    have h := S.eq_ceq (Ne.symm hy) (Ne.symm hx) (hin y x z hxy.symm hy hx) (hout y x z hxy.symm hy hx)
    exact S.mp (S.h5 x y) (S.toLogic.existsMono x h)) S.memVacuity

end Sys

end OpenTuring.Calculus.SevenHead.Generic
