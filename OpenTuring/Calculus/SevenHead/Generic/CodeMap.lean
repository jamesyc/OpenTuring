module
public import OpenTuring.Calculus.SevenHead.Generic.Logic
@[expose] public section

/-! Transport a calculus across codes that preserve logical operations up to
provable equivalence. A finite template proves every fixed axiom scheme once;
the codes substituted into its holes may be nonstandard. -/
namespace OpenTuring.Calculus.SevenHead.Generic
open Logic
universe u v

inductive CodeTemplate (X : Type u)
  | atom : X → CodeTemplate X
  | bot : CodeTemplate X
  | imp : CodeTemplate X → CodeTemplate X → CodeTemplate X
  | all : X → CodeTemplate X → CodeTemplate X

namespace CodeTemplate
variable {X : Type u} {Y : Type v}
def eval (C : Codes Y) (atom label : X → Y) : CodeTemplate X → Y
  | .atom a => atom a
  | .bot => C.bot
  | .imp a b => C.imp (eval C atom label a) (eval C atom label b)
  | .all x a => C.all (label x) (eval C atom label a)
end CodeTemplate

structure CodeMap {X : Type u} {Y : Type v} (C : Codes X) (S : Logic Y) where
  formula : X → Y
  label : X → Y
  imp (a b : X) : S.Prov (S.iff (formula (C.imp a b)) (S.imp (formula a) (formula b)))
  all (x a : X) : S.Prov (S.iff (formula (C.all x a)) (S.all (label x) (formula a)))
  bot : S.Prov (S.iff (formula C.bot) S.bot)

namespace CodeMap
variable {X : Type u} {Y : Type v} {C : Codes X} {S : Logic Y} (f : CodeMap C S)

theorem template (t : CodeTemplate X) :
    S.Prov (S.iff (f.formula (t.eval C id id)) (t.eval S.toCodes f.formula f.label)) := by
  induction t with
  | atom a => exact (Ctx.iffRefl _).empty
  | bot => exact f.bot
  | imp a b ha hb => exact (Ctx.iffTrans (.thm (f.imp _ _))
      (Ctx.impCongr (.thm ha) (.thm hb))).empty
  | all x a ha => exact (Ctx.iffTrans (.thm (f.all _ _))
      (.thm (S.allIff (f.label x) ha))).empty

theorem preserves (t : CodeTemplate X) :
    S.Prov (f.formula (t.eval C id id)) ↔
      S.Prov (t.eval S.toCodes f.formula f.label) :=
  ⟨fun p => ((Ctx.thm (f.template t)).iffMp (.thm p)).empty,
   fun p => ((Ctx.thm (f.template t)).iffMpr (.thm p)).empty⟩

theorem neg (a : X) : S.Prov (S.iff (f.formula (C.neg a)) (S.neg (f.formula a))) :=
  f.template (.imp (.atom a) .bot)

theorem and (a b : X) :
    S.Prov (S.iff (f.formula (C.and a b)) (S.and (f.formula a) (f.formula b))) :=
  f.template (.imp (.imp (.atom a) (.imp (.atom b) .bot)) .bot)

theorem iff (a b : X) :
    S.Prov (S.iff (f.formula (C.iff a b)) (S.iff (f.formula a) (f.formula b))) :=
  f.template (.imp (.imp (.imp (.atom a) (.atom b))
    (.imp (.imp (.atom b) (.atom a)) .bot)) .bot)

theorem ex (x a : X) :
    S.Prov (S.iff (f.formula (C.ex x a)) (S.ex (f.label x) (f.formula a))) :=
  f.template (.imp (.all x (.imp (.atom a) .bot)) .bot)

/-- The source calculus inherits every propositional and quantifier axiom. -/
def logic : Logic X where
  toCodes := C
  Prov a := S.Prov (f.formula a)
  mp ha hab := S.mp ha (((Ctx.thm (f.imp _ _)).iffMp (.thm hab)).empty)
  gen x {_} ha := ((Ctx.thm (f.all x _)).iffMpr (.thm (S.gen (f.label x) ha))).empty
  k a b := (f.preserves (.imp (.atom a) (.imp (.atom b) (.atom a)))).mpr
    (S.k (f.formula a) (f.formula b))
  s a b c := (f.preserves (.imp (.imp (.atom a) (.imp (.atom b) (.atom c)))
    (.imp (.imp (.atom a) (.atom b)) (.imp (.atom a) (.atom c))))).mpr
    (S.s (f.formula a) (f.formula b) (f.formula c))
  peirce a b := (f.preserves (.imp (.imp (.imp (.atom a) (.atom b)) (.atom a)) (.atom a))).mpr
    (S.peirce (f.formula a) (f.formula b))
  r2 x a b := (f.preserves (.imp (.all x (.imp (.atom a) (.atom b)))
    (.imp (.all x (.atom a)) (.all x (.atom b))))).mpr
    (S.r2 (f.label x) (f.formula a) (f.formula b))
  h1 x a := (f.preserves (.imp (.imp (.all x (.imp (.all x (.atom a)) .bot)) .bot)
    (.atom a))).mpr (S.h1 (f.label x) (f.formula a))
  universalVacuity x y a h := (f.preserves (.imp (.all y (.atom a))
    (.all x (.all y (.atom a))))).mpr (S.universalVacuity (f.label x) (f.label y)
      (f.formula a) ((f.preserves (.imp (.atom a) (.all x (.atom a)))).mp h))

end CodeMap

namespace Logic
variable {X : Type u} (S : Logic X)

/-- Universal quantification commutes with conjunction. -/
theorem allAnd (x a b : X) :
    S.Prov (S.iff (S.all x (S.and a b)) (S.and (S.all x a) (S.all x b))) := by
  have left : S.Prov (S.imp (S.and a b) a) := (Ctx.head.andLeft).deduction.empty
  have right : S.Prov (S.imp (S.and a b) b) := (Ctx.head.andRight).deduction.empty
  have introBoth : S.Prov (S.imp a (S.imp b (S.and a b))) :=
    (Ctx.andIntro (Ctx.head.up b) Ctx.head).deduction.deduction.empty
  apply Ctx.empty
  apply Ctx.iffIntro
  · exact Ctx.andIntro (Ctx.head.mp (.thm (S.liftImp x left)))
      (Ctx.head.mp (.thm (S.liftImp x right)))
  · exact Ctx.head.andRight.forallMp x
      (Ctx.head.andLeft.forallMp x (.thm (S.gen x introBoth)))

end Logic
end OpenTuring.Calculus.SevenHead.Generic
