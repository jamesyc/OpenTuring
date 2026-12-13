module
public import I0_387.Source.NamedLogic

@[expose] public section

namespace I0_387Native.NamedTransport

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Calculus.SevenHead.Generic OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.Calculus.TaggedExpressions (modelCodes)

variable (C : CalculusConfig)
local notation "K" => EqLogic.toLogic (namedLogic C)
local notation "N" => namedLogic C

private theorem extensionality_clause (a b z : Nat) (za : z ≠ a) (zb : z ≠ b) :
    (K).Prov ((K).imp ((K).all z ((K).imp ((K).mem z a) ((K).mem z b)))
      ((K).imp ((K).all z ((K).imp ((K).mem z b) ((K).mem z a))) ((N).E a b))) := by
  have fields := Logic.Ctx.thm (S := ((C.rules (V := Nat)).hilbert)) (Γ := [])
    ((C.rules (V := Nat)).bundle za zb)
  have ext := fields.andRight.andLeft.empty
  simpa [namedLogic, CalculusConfig.translatedLogic, OpenTuring.Internal.codes, CalculusConfig.rules,
    ArithmeticCalculus.rules, NativeHilbert.Rules.hilbert, CalculusConfig.Prov, modelCodes, I0_387.Source.AX.factors,
    I0_387.Source.AX.subset, NativeRules.constructors] using ext

theorem eq_atom (a b : Nat) (za : rlab 0 ≠ a) (zb : rlab 0 ≠ b) :
    (K).Prov ((K).iff (ceqv a b) ((N).E a b)) := by
  let z : Nat := rlab 0
  have first {p q : Nat} : (K).Prov ((K).imp ((K).all z ((K).iff p q)) ((K).all z ((K).imp p q))) :=
    (K).liftImp z ((Logic.Ctx.head (S := K) (Γ := []) (a := (K).iff p q)).andLeft.deduction.empty)
  have second {p q : Nat} : (K).Prov ((K).imp ((K).all z ((K).iff p q)) ((K).all z ((K).imp q p))) :=
    (K).liftImp z ((Logic.Ctx.head (S := K) (Γ := []) (a := (K).iff p q)).andRight.deduction.empty)
  have conjunction : (K).Ctx [ceqv a b] ((K).all z ((K).iff ((K).mem z a) ((K).mem z b))) := by
    exact (Logic.Ctx.head (S := K) (Γ := []) (a := ceqv a b)).andLeft
  have forward : (K).Ctx [ceqv a b] ((N).E a b) :=
    .mp (.mp conjunction (.thm second))
      (.mp (.mp conjunction (.thm first)) (.thm (extensionality_clause C a b z za zb)))
  have symm : (K).Ctx [((N).E a b)] ((N).E b a) :=
    .mp .head (.thm ((N).eSymm a b trivial trivial))
  have inBack := (Logic.Ctx.mp symm (.thm (namedLogic_mem_right C b a z))).deduction.empty
  have outBack := (Logic.Ctx.mp symm (.thm (namedLogic_mem_left C b a z))).deduction.empty
  have backward := (K).ceq_of_membership ((N).eVac a b z za zb trivial trivial trivial)
    (namedLogic_mem_right C a b z) inBack (namedLogic_mem_left C a b z) outBack
  exact (Logic.Ctx.iffIntro forward (.mp .head (.thm backward))).empty

private theorem existential_conj {p q x : Nat}
    (vac : (K).Prov ((K).imp p ((K).all x p))) :
    (K).Prov ((K).iff ((K).and p ((K).ex x q)) ((K).ex x ((K).and p q))) := by
  have matrix : (K).Ctx [p] ((K).imp q ((K).and p q)) :=
    (Logic.Ctx.andIntro (.hyp (by simp)) .head).deduction
  have general : (K).Ctx [p] ((K).all x ((K).imp q ((K).and p q))) :=
    matrix.generalize x (fun h hh => List.mem_singleton.mp hh ▸ vac)
  have start : (K).Ctx [((K).and p ((K).ex x q))] ((K).and p ((K).ex x q)) := .head
  have into := Logic.Ctx.exMp x (general.cut (fun _ mem => List.mem_singleton.mp mem ▸ start.andLeft))
    start.andRight
  have endHyp : (K).Ctx [((K).ex x ((K).and p q))] ((K).ex x ((K).and p q)) := .head
  have left : (K).Prov ((K).imp ((K).and p q) p) :=
    (Logic.Ctx.head (S := K) (Γ := []) (a := (K).and p q)).andLeft.deduction.empty
  have right : (K).Prov ((K).imp ((K).and p q) q) :=
    (Logic.Ctx.head (S := K) (Γ := []) (a := (K).and p q)).andRight.deduction.empty
  have back := Logic.Ctx.andIntro (Logic.Ctx.existsElim x vac (.thm ((K).gen x left)) endHyp)
    (.mp endHyp (.thm ((K).existsMono x right)))
  exact (Logic.Ctx.iffIntro into back).empty

private theorem transport_member {a b p q : Nat} (ha : a ≠ rlab 0) (hb : b ≠ rlab 0)
    (there : (K).Prov ((K).imp ((N).E a b) ((K).imp p q)))
    (back : (K).Prov ((K).imp ((N).E b a) ((K).imp q p))) :
    (K).Prov ((K).imp (ceqv a b) ((K).iff p q)) := by
  have primitive : (K).Ctx [ceqv a b] ((N).E a b) :=
    (Logic.Ctx.thm (eq_atom C a b ha.symm hb.symm)).iffMp .head
  have reversed := primitive.mp (.thm ((N).eSymm a b trivial trivial))
  exact (Logic.Ctx.andIntro (primitive.mp (.thm there)) (reversed.mp (.thm back))).deduction.empty

private theorem member_exists (a b u : Nat) (right : Bool)
    (ua : u ≠ a) (ub : u ≠ b) (ha : a ≠ rlab 0) (hb : b ≠ rlab 0) (hu : u ≠ rlab 0) :
    let rel := if right then ceqv b u else ceqv a u
    let body := if right then (K).mem a u else (K).mem u b
    (K).Prov ((K).iff ((K).ex u ((K).and rel body)) ((K).mem a b)) := by
  let L := C.translatedEquality (V := Nat)
  have step : let rel := if right then ceqv b u else ceqv a u
      let body := if right then (K).mem a u else (K).mem u b
      (K).Prov ((K).imp rel ((K).iff ((K).mem a b) body)) := by
    cases right
    · exact transport_member C ha hu (namedLogic_mem_left C a u b) (namedLogic_mem_left C u a b)
    · exact transport_member C hb hu (namedLogic_mem_right C b u a) (namedLogic_mem_right C u b a)
  have witness : let rel := if right then ceqv b u else ceqv a u
      (K).Prov ((K).ex u rel) := by
    cases right
    · exact L.witness u a ua hu ha
    · exact L.witness u b ub hu hb
  dsimp only at step witness ⊢
  generalize hr : (if right = true then ceqv b u else ceqv a u) = rel at step witness ⊢
  generalize hm : (if right = true then (K).mem a u else (K).mem u b) = body at step ⊢
  have vac := (N).memVac a b u ua ub
  have pairHyp : (K).Ctx [((K).and rel body)] ((K).and rel body) := .head
  have reversed := (Logic.Ctx.mp pairHyp.andLeft (.thm step)).iffMpr pairHyp.andRight
  have outward : (K).Ctx [((K).ex u ((K).and rel body))] ((K).mem a b) :=
    Logic.Ctx.existsElim u vac (.thm ((K).gen u reversed.deduction.empty)) .head
  have start : (K).Ctx [rel, (K).mem a b] rel := .head
  have original : (K).Ctx [rel, (K).mem a b] ((K).mem a b) := Logic.Ctx.head.up rel
  have fresh := Logic.Ctx.andIntro start ((Logic.Ctx.mp start (.thm step)).iffMp original)
  have build := fresh.deduction.generalize u (fun p hp => List.mem_singleton.mp hp ▸ vac)
  exact (Logic.Ctx.iffIntro outward (Logic.Ctx.exMp u build (.thm witness))).empty

theorem mem_atom (a b : Nat) (ha : NotRes a) (hb : NotRes b) :
    (K).Prov ((K).iff (atomL (1 : Nat) a b) ((K).mem a b)) := by
  let u := rlab (1 : Nat)
  let v := rlab (2 : Nat)
  let A := ceqv a u
  let B := ceqv b v
  let M := (K).mem u v
  have distinct (i j : Nat) (h : i ≠ j) : rlab i ≠ rlab j := by
    simpa [rlab] using h
  have uv : u ≠ v := distinct 1 2 (by decide)
  have uz : u ≠ rlab 0 := distinct 1 0 (by decide)
  have vz : v ≠ rlab 0 := distinct 2 0 (by decide)
  have left := member_exists C a b u false ha.2.1.symm hb.2.1.symm ha.1 hb.1 uz
  have right := member_exists C u b v true uv.symm hb.2.2.symm uz hb.1 vz
  have vac := (K).ceq_vac (N).memVac vz ha.2.2.symm uv.symm
  have assoc : (K).Prov ((K).iff ((K).and ((K).and A B) M) ((K).and A ((K).and B M))) := by
    have l : (K).Ctx [((K).and ((K).and A B) M)] ((K).and ((K).and A B) M) := .head
    have r : (K).Ctx [((K).and A ((K).and B M))] ((K).and A ((K).and B M)) := .head
    exact (Logic.Ctx.iffIntro (.andIntro l.andLeft.andLeft (.andIntro l.andLeft.andRight l.andRight))
      (.andIntro (.andIntro r.andLeft r.andRight.andLeft) r.andRight.andRight)).empty
  have shifted := (Logic.Ctx.thm (Γ := []) ((K).existsIff v assoc)).iffTrans
    (Logic.Ctx.iffSymm (.thm (existential_conj C (p := A) (q := (K).and B M) vac)))
  have compare := shifted.iffTrans (Logic.Ctx.andCongr (.iffRefl A) (.thm right))
  have result := (Logic.Ctx.thm (Γ := []) ((K).existsIff u compare.empty)).iffTrans (.thm left)
  have packed : atomL (1 : Nat) a b = (K).ex u ((K).ex v ((K).and ((K).and A B) M)) := by
    rw [atomL, if_neg (show (1 : Nat) ≠ 0 by decide)]
    rfl
  rw [packed]
  exact result.empty

end I0_387Native.NamedTransport
