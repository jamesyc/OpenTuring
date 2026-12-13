/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

-/
module

public import OpenTuring.Machine.ListWindow.Traversal
public import OpenTuring.RegisterMachine.Decoder.Soundness
public import OpenTuring.RegisterMachine.RegisterList
public import OpenTuring.RegisterMachine.Tape.UnaryDecoderProtocol
public import OpenTuring.Machine.Binary.Terminal.Window
public import OpenTuring.Machine.Binary.Terminal.Simulation

/-! Checked window exits realize the left-shifting unary register protocol on a binary tape. -/

@[expose] public section

namespace OpenTuring.RegisterMachine.UnaryDecoder

open OpenTuring.Machine.Binary.Terminal OpenTuring.RegisterMachine
open OpenTuring.Machine.Binary.Terminal.Window OpenTuring.RegisterMachine.UnaryFrame
open OpenTuring.RegisterMachine (Program State ReachesFrame)
open OpenTuring.Machine.Binary.Terminal (runningStep advance_to_active haltsFrom_iff_partial)

namespace LeftShiftArithHW

/-- Fast address-to-gate / address-to-root runner. -/
def runAddress {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (stop : Fin N → List Bool → Bool)
    (resume : ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool))
    (f : ℕ) (p : List Bool) : Option (Fin N × List Bool × List Bool) :=
  let addr := ((p.drop 1).take hw.winWidth).map (!·)
  let pad := List.replicate (hw.winWidth - (p.drop 1).length) true
  match addr, treeWinR hw.homeGuard p with
  | bit :: path, b :: right =>
    match transition M hw.root b with
    | (w, false, some next) => OpenTuring.Machine.ListWindow.follow (transition M) stop resume pad path f next (bit :: w :: right)
    | _ => twRun1 M stop f hw.root (addr ++ pad) (b :: right)
  | _, right => twRun1 M stop f hw.root (addr ++ pad) right

theorem runAddress_eq {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R)
    (stop : Fin N → List Bool → Bool)
    (resume : ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool))
    (hr : resume = twRun M stop) (f : ℕ) (p : List Bool) :
    hw.runAddress M stop resume f p =
      twRun1 M stop f hw.root (treeWinL hw.winWidth p) (treeWinR hw.homeGuard p) := by
  unfold runAddress treeWinL
  dsimp only
  cases ((p.drop 1).take hw.winWidth).map (!·) with
  | nil => rfl
  | cons bit path =>
    cases treeWinR hw.homeGuard p with
    | nil => rfl
    | cons b right =>
      cases htr : transition M hw.root b with
      | mk w tail =>
        obtain ⟨rightward, next⟩ := tail
        cases rightward <;> cases next <;>
          simp [htr, OpenTuring.Machine.ListWindow.run1, OpenTuring.Machine.ListWindow.step,
            OpenTuring.Machine.ListWindow.follow_eq (transition M) stop resume hr]


/-- Stop predicate: left edge of window (`wl = []`). -/
def atGate {N : ℕ} (_ : Fin N) (wl : List Bool) : Bool := wl.isEmpty

/-- Stop predicate: root cell (`q = hw.root ∧ wl.length = hw.winWidth`). -/
def atRoot {N R : ℕ} (hw : LeftShiftArithHW N R) (q : Fin N) (wl : List Bool) : Bool :=
  decide (q = hw.root) && (wl.length == hw.winWidth)

/-- Fast gate-resumer (short-circuits padding `true`s when `M.trans q true = go true .left q`). -/
def resumeGate {N : ℕ} (M : TM N) :
    ℕ → Fin N → List Bool → List Bool → Option (Fin N × List Bool × List Bool)
  | f, q, left, true :: right =>
    if left.length < f && left.all id && (M.trans q true == Transition.go true .left q) then
      some (q, [], left ++ true :: right)
    else twRun M atGate f q left (true :: right)
  | f, q, left, right => twRun M atGate f q left right

private theorem all_id_eq_replicate {bs : List Bool} (h : bs.all id = true) :
    bs = List.replicate bs.length true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at h
    rcases h with ⟨rfl, hbs⟩
    rw [List.length_cons, List.replicate_succ, ← ih hbs]

theorem resumeGate_eq {N : ℕ} (M : TM N) : resumeGate M = twRun M atGate := by
  funext f q left right
  cases right with
  | nil => rfl
  | cons bit right =>
    cases bit with
    | false => rfl
    | true =>
      unfold resumeGate
      dsimp only
      by_cases h : (left.length < f && left.all id && (M.trans q true == Transition.go true .left q)) =
        true
      · rw [ite_eq_left h]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with ⟨⟨hlen, hall⟩, hrow⟩
        have hf : left.length + (f - left.length - 1) + 1 = f := by omega
        have run := OpenTuring.Machine.ListWindow.run_leftPadding (transition M) q (by simp [transition, hrow]) left.length (f - left.length - 1) right
        rw [hf, List.replicate_succ', List.append_assoc, ← all_id_eq_replicate hall] at run
        exact run.symm
      · rw [ite_eq_right h]

/-- Fast arithmetic return runner (short-circuits leading `true` padding via `twRun_rightPadding`).
Guard `q ≠ hw.root` guarantees soundness even under closed-partition state merging. -/
def runReturn {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (q : Fin N) (wl wr : List Bool) : Option (Fin N × List Bool × List Bool) :=
  let pad := wr.takeWhile id
  if !decide (q = hw.root) && (M.trans q true == Transition.go true .right q) && (pad.length ≤ f) then
    twRun M hw.atRoot (f - pad.length) q (pad ++ wl) (wr.dropWhile id)
  else twRun M hw.atRoot f q wl wr

private theorem all_takeWhile_id (xs : List Bool) : (xs.takeWhile id).all id = true := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true => simp [List.takeWhile, ih]

private theorem takeWhile_append_dropWhile_id (xs : List Bool) :
    xs.takeWhile id ++ xs.dropWhile id = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true => simp [List.takeWhile, List.dropWhile, ih]

theorem runReturn_eq {N R : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (q : Fin N) (wl wr : List Bool) :
    hw.runReturn M f q wl wr = twRun M hw.atRoot f q wl wr := by
  unfold runReturn
  dsimp only
  by_cases h : (!decide (q = hw.root) && (M.trans q true == Transition.go true .right q) &&
      ((wr.takeWhile id).length ≤ f)) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨hne, hrow⟩, hle⟩
    have hlive : ∀ l, hw.atRoot q l = false := by
      intro l
      simp [atRoot, hne]
    have run := OpenTuring.Machine.ListWindow.run_rightPadding (transition M) q (by simp [transition, hrow]) hw.atRoot hlive
      (wr.takeWhile id).length (f - (wr.takeWhile id).length) wl (wr.dropWhile id)
    rw [Nat.add_sub_of_le hle, ← all_id_eq_replicate (all_takeWhile_id wr),
      takeWhile_append_dropWhile_id] at run
    exact run.symm
  · rw [ite_eq_right h]

/-- Decidable check that `(wl, wr)` matches the canonical root window for `tgt : Fin P`. -/
def frameIs {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (tgt : Fin P) (wl wr : List Bool) : Bool :=
  (wl == treeWinL hw.winWidth (sitePath tgt)) && (wr == treeWinR hw.homeGuard (sitePath tgt))

/-- Decidable check for the return corridor from window cell 1 (`[true]`, `rest`) back to `tgt`. -/
def backTo {N R P : ℕ} (M : TM N) (hw : LeftShiftArithHW N R) (f : ℕ)
    (sitePath : Fin P → List Bool) (q : Fin N) (wr : List Bool) (tgt : Fin P) : Bool :=
  match wr with
  | true :: rest =>
    match hw.runReturn M f q [true] rest with
    | some (_, wl', wr') => hw.frameIs sitePath tgt wl' wr'
    | none => false
  | _ => false

/-- The physical observations used by the native register instruction checker. -/
def decoderChecks {N R P : Nat} (hw : LeftShiftArithHW N R) (M : TM N) (fuel : Nat)
    (sitePath : Fin P → List Bool) : OpenTuring.RegisterMachine.DecoderChecks (Fin R) (Fin P) (Fin N) (List Bool) where
  enter pc := (hw.runAddress M atGate (resumeGate M) fuel (sitePath pc)).map fun (q, _, wr) => (q, wr)
  incrementSelector r := hw.chainI (r.val + 2)
  decrementSelector r := hw.chainD (r.val + 2)
  returnSuccess tape next := hw.backTo M fuel sitePath hw.readSuccess tape next
  returnZero tape next := hw.backTo M fuel sitePath hw.readZero tape next
  jump pc next :=
    match hw.runAddress M hw.atRoot (twRun M hw.atRoot) fuel (sitePath pc) with
    | some (_, wl, wr) => hw.frameIs sitePath next wl wr
    | none => false
  halt pc := twRunHalt M fuel hw.root (treeWinL hw.winWidth (sitePath pc))
    (treeWinR hw.homeGuard (sitePath pc))

def checkTreeSite {N R P : Nat} (M : TM N) (hw : LeftShiftArithHW N R) (f : Nat)
    (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (pc : Fin P) : Bool :=
  (hw.decoderChecks M f sitePath).checkInstruction pc (prog pc)

theorem checkTreeSite_eq {N R P : Nat} (M : TM N) (hw : LeftShiftArithHW N R) (f : Nat)
    (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (pc : Fin P) :
    hw.checkTreeSite M f prog sitePath pc =
    let p := sitePath pc
    match prog pc with
    | .inc r nxt =>
      match hw.runAddress M atGate (resumeGate M) f p with
      | some (q, _, wr) =>
        decide (q = hw.chainI (r.val + 2)) && hw.backTo M f sitePath hw.readSuccess wr nxt
      | none => false
    | .decNZ r zNxt nzNxt =>
      match hw.runAddress M atGate (resumeGate M) f p with
      | some (q, _, wr) =>
        decide (q = hw.chainD (r.val + 2)) &&
        hw.backTo M f sitePath hw.readZero wr zNxt &&
        hw.backTo M f sitePath hw.readSuccess wr nzNxt
      | none => false
    | .jmp tgt =>
      match hw.runAddress M hw.atRoot (twRun M hw.atRoot) f p with
      | some (_, wl', wr') => hw.frameIs sitePath tgt wl' wr'
      | none => false
    | .halt =>
      twRunHalt M f hw.root (treeWinL hw.winWidth p) (treeWinR hw.homeGuard p) := by
  unfold checkTreeSite
  cases h : prog pc with
  | inc r next | decNZ r zero next =>
    cases route : hw.runAddress M atGate (resumeGate M) f (sitePath pc) with
    | none =>
      simp [OpenTuring.RegisterMachine.DecoderChecks.checkInstruction,
        decoderChecks, route]
    | some result =>
      obtain ⟨q, l, r⟩ := result
      simp [OpenTuring.RegisterMachine.DecoderChecks.checkInstruction,
        decoderChecks, route]
      exact Bool.eq_iff_iff.mpr (by
        simp [Bool.and_eq_true, decide_eq_true_eq]
        intros
        exact ⟨of_decide_eq_true, decide_eq_true⟩)
  | jmp next => rfl
  | halt => rfl

def liveSuccsOk {R P : Nat} (prog : Program (Fin R) (Fin P)) (live : Fin P → Bool) (pc : Fin P) : Bool :=
  OpenTuring.RegisterMachine.successorsLive live (prog pc)

theorem liveSuccsOk_eq {R P : Nat} (prog : Program (Fin R) (Fin P)) (live : Fin P → Bool) (pc : Fin P) :
    liveSuccsOk prog live pc =
      match prog pc with
      | .inc _ next | .jmp next => live next
      | .decNZ _ zero positive => live zero && live positive
      | .halt => true := by
  unfold liveSuccsOk
  cases prog pc <;> rfl

def checkLiveSite {N R P : Nat} (M : TM N) (hw : LeftShiftArithHW N R) (f : Nat)
    (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool) (pc : Fin P) : Bool :=
  if live pc then liveSuccsOk prog live pc && hw.checkTreeSite M f prog sitePath pc else true

theorem checkLiveSite_eq_native {N R P : Nat} (M : TM N) (hw : LeftShiftArithHW N R) (f : Nat)
    (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool) (live : Fin P → Bool) (pc : Fin P) :
    hw.checkLiveSite M f prog sitePath live pc =
      (hw.decoderChecks M f sitePath).checkLiveSite (prog)
        live pc := rfl

/-- Canonical Zipper frame configuration for `LeftShiftArithHW`. -/
def frameZConfig {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (base : ℤ) (ρ : List Bool) (pc : Fin P) (regs : Fin R → ℕ) (n : ℕ) : ZConfig N :=
  ⟨some hw.root, base,
    ⟨treeWinL hw.winWidth (sitePath pc) ++ List.replicate n true ++
        [false, false] ++ registerBits (List.ofFn regs) [],
      !((sitePath pc).headD false),
      hw.homeGuard ++ ρ⟩⟩

/-- Canonical `Config N` representation relation (existentially quantifying padding `n`). -/
def Rep {N R P : ℕ} (hw : LeftShiftArithHW N R) (sitePath : Fin P → List Bool)
    (base : ℤ) (ρ : List Bool) (s : State (Fin R) (Fin P)) (c : Config N) : Prop :=
  ∃ n : ℕ, c = (hw.frameZConfig sitePath base ρ s.pc s.regs n).toConfig

private theorem frame_active {N R P : Nat} (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (base : Int) (tail : List Bool)
    {s : State (Fin R) (Fin P)} {c : Config N} (frame : hw.Rep sitePath base tail s c) :
    ¬c.IsHalted := by
  obtain ⟨n, rfl⟩ := frame
  simp [frameZConfig, ZConfig.toConfig, Config.IsHalted]

private theorem reaches_frame {N R P : Nat} (M : TM N) (hw : LeftShiftArithHW N R)
    (sitePath : Fin P → List Bool) (base : Int) (tail : List Bool)
    {s t : State (Fin R) (Fin P)} {c : Config N}
    (start : hw.Rep sitePath base tail s c)
    (steps : ∃ k, 0 < k ∧ hw.Rep sitePath base tail t (M.steps k c)) :
    ReachesFrame (runningStep M) (hw.Rep sitePath base tail) c t := by
  obtain ⟨k, positive, finish⟩ := steps
  exact ⟨k, _, positive, advance_to_active M (hw.frame_active sitePath base tail start)
    (hw.frame_active sitePath base tail finish), finish⟩

/-- Soundness of the concrete gate and tape routines. -/
theorem decoder_sound {N R P : Nat} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : Nat) (sitePath : Fin P → List Bool) (base : Int) (ρ : List Bool)
    (hhw : hw.checkArithHW M = true) :
    (hw.decoderChecks M f sitePath).Sound (runningStep M) (hw.Rep sitePath base ρ) := by
  have checkedRows := hw.checked M hhw
  have hchI0 := checkedRows.chainIBase
  have hchD0 := checkedRows.chainDBase
  have hchStep := checkedRows.chainRows
  have hcopy0_0 := checkedRows.copy0Off
  have hcopy0_1 := checkedRows.copy0On
  have hcopy1_0 := checkedRows.copy1Off
  have hcopy1_1 := checkedRows.copy1On
  have hdelB0 := checkedRows.delBeginOff
  have hdelB1 := checkedRows.delBeginOn
  have hdelT0 := checkedRows.delTestOff
  have hdelT1 := checkedRows.delTestOn
  have hgate0 := checkedRows.gateOff
  have hgate1 := checkedRows.gateOn
  have hretS0 := checkedRows.returnSuccessOff
  have hretS1 := checkedRows.returnSuccessOn
  have hretZ0 := checkedRows.returnZeroOff
  have hretZ1 := checkedRows.returnZeroOn
  have hreadS1 := checkedRows.readSuccessOn
  have hreadZ1 := checkedRows.readZeroOn
  have decSound (st : State (Fin R) (Fin P)) (kReg : Fin R) (zNxt nzNxt : Fin P)
      (n : Nat) (hsc : (hw.decoderChecks M f sitePath).checkInstruction st.pc
        (.decNZ kReg zNxt nzNxt) = true) :
      ∃ k, 0 < k ∧ hw.Rep sitePath base ρ
        (match st.regs kReg with
         | 0 => ⟨zNxt, st.regs⟩
         | r + 1 => ⟨nzNxt, OpenTuring.Store.set st.regs kReg r⟩)
        (M.steps k (hw.frameZConfig sitePath base ρ st.pc st.regs n).toConfig) := by
    change hw.checkTreeSite M f (fun _ => (.decNZ kReg zNxt nzNxt)) sitePath st.pc = true at hsc
    rw [checkTreeSite_eq] at hsc
    dsimp only at hsc
    let Lout := List.replicate n true ++ [false, false] ++ registerBits (List.ofFn st.regs) []
    have hlenW : (treeWinL hw.winWidth (sitePath st.pc)).length = hw.winWidth :=
      treeWinL_length hw.winWidth (sitePath st.pc)
    rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath st.pc)] at hsc
    cases hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath st.pc)) (treeWinR hw.homeGuard (sitePath st.pc)) with
    | none => simp [hrunG] at hsc
    | some resG =>
      rcases resG with ⟨qG, wlG, wrG⟩
      simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨⟨hqG, hbackZ⟩, hbackNZ⟩
      subst hqG
      have hwlG : wlG = [] := by
        have hstop_at : ∀ f0 q0 wl0 wr0,
          twRun M atGate f0 q0 wl0 wr0 = some (hw.chainD (kReg.val + 2), wlG, wrG) →
            atGate (hw.chainD (kReg.val + 2)) wlG = true := by
          intro f0
          induction f0 with
          | zero => intro _ _ _ h; simp [twRun_zero] at h
          | succ f0 ih =>
            intro q0 wl0 wr0 h
            unfold twRun OpenTuring.Machine.ListWindow.run at h
            split at h
            · rename_i hs
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, _⟩
              exact hs
            · cases hst0 : twStep M q0 wl0 wr0 with
              | none => simp [hst0] at h
              | some res0 =>
                rcases res0 with ⟨oq, w1, r1⟩
                cases oq with
                | none => simp [hst0] at h
                | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
        unfold twRun1 OpenTuring.Machine.ListWindow.run1 at hrunG
        cases hst0 : twStep M hw.root (treeWinL hw.winWidth (sitePath st.pc))
            (treeWinR hw.homeGuard (sitePath st.pc)) with
        | none => simp [hst0] at hrunG
        | some res0 =>
          rcases res0 with ⟨oq, w1, r1⟩
          cases oq with
          | none => simp [hst0] at hrunG
          | some q1 =>
            simp only [hst0] at hrunG
            have hat := hstop_at f q1 w1 r1 hrunG
            simpa [atGate, List.isEmpty_iff] using hat
      subst hwlG
      unfold backTo at hbackZ hbackNZ
      cases wrG with
      | nil => simp at hbackZ
      | cons bG rest =>
        cases bG with
        | false => simp at hbackZ
        | true =>
          dsimp only at hbackZ hbackNZ
          rw [hw.runReturn_eq M f hw.readZero [true] rest] at hbackZ
          rw [hw.runReturn_eq M f hw.readSuccess [true] rest] at hbackNZ
          cases hrest_eq : rest with
          | nil =>
            cases f with
            | zero => simp [twRun_zero] at hbackZ
            | succ f' =>
              rw [hrest_eq] at hbackZ
              unfold twRun OpenTuring.Machine.ListWindow.run at hbackZ
              by_cases hat : hw.atRoot hw.readZero [true] = true
              · simp [hat, frameIs, treeWinR] at hbackZ
              · simp [hat, OpenTuring.Machine.ListWindow.step] at hbackZ
          | cons cRest rsRest =>
            rw [hrest_eq] at hrunG hbackZ hbackNZ
            rcases twRun1_sound M hw.winWidth base Lout ρ atGate f hrunG with ⟨kG, hkGpos, hzG⟩
            let pre := regPrefix st.regs kReg
            let post := regSuffix st.regs kReg
            have hpre_len : pre.length = kReg.val := regPrefix_length st.regs kReg
            have hsplit := ofFn_split st.regs kReg
            have hk_bound : kReg.val + 2 ≤ R + 1 := by omega
            have hchD_top1 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.2.2
            have hchD_top0 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.2.1
            have hB1 :=
              TM.zsteps_scanLeft_replicate M (hw.chainD (kReg.val + 2)) true true (n + 1)
              (cRest :: rsRest ++ ρ) (false :: registerBits (List.ofFn st.regs) []) false
              (base - (hw.winWidth : ℤ)) hchD_top1
            have hzG' : M.zsteps kG (hw.frameZConfig sitePath base ρ st.pc st.regs n) =
                ⟨some (hw.chainD (kReg.val + 2)), base - (hw.winWidth : ℤ),
                  Zipper.withLeftPrefix (cRest :: rsRest ++ ρ) (List.replicate (n + 1) true) false
                    (false :: registerBits (List.ofFn st.regs) [])⟩ := by
              have hzG0 : M.zsteps kG (hw.frameZConfig sitePath base ρ st.pc st.regs n) =
                  ⟨some (hw.chainD (kReg.val + 2)), base + (0 : ℤ) - (hw.winWidth : ℤ),
                    ⟨Lout, true, cRest :: (rsRest ++ ρ)⟩⟩ := by
                simpa [frameZConfig, Lout, hlenW, List.append_assoc] using hzG
              rw [hzG0]
              exact ZConfig.ext rfl (by dsimp only; omega)
                (by
                  simp [Lout, List.replicate_succ, Zipper.withLeftPrefix_cons, List.append_assoc])
            -- Helper to extract `q = hw.root` from `twRun M hw.atRoot`
            have hstop_root : ∀ (q0 : Fin N) (qR : Fin N) (wlR wrR : List Bool),
                twRun M hw.atRoot f q0 [true] (cRest :: rsRest) = some (qR, wlR, wrR) →
                qR = hw.root := by
              intro q0 qR wlR wrR hrun
              have haux : ∀ f0 q1 wl1 wr1, twRun M hw.atRoot f0 q1 wl1 wr1 = some (qR, wlR, wrR) →
                  hw.atRoot qR wlR = true := by
                intro f0
                induction f0 with
                | zero => intro _ _ _ h; simp [twRun_zero] at h
                | succ f0 ih =>
                  intro q1 wl1 wr1 h
                  unfold twRun OpenTuring.Machine.ListWindow.run at h
                  split at h
                  · rename_i hs
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩; exact hs
                  · cases hst0 : twStep M q1 wl1 wr1 with
                    | none => simp [hst0] at h
                    | some res0 =>
                      rcases res0 with ⟨oq, w2, r2⟩
                      cases oq with
                      | none => simp [hst0] at h
                      | some q2 => simp only [hst0] at h; exact ih q2 w2 r2 h
              have hat := haux f q0 [true] (cRest :: rsRest) hrun
              simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
              exact hat.1
            -- Case split on `st.regs kReg` (`0` vs `r + 1`)!
            cases hrk : st.regs kReg with
            | zero =>
              cases hrunZ : twRun M hw.atRoot f hw.readZero [true] (cRest :: rsRest) with
              | none => simp [hrunZ] at hbackZ
              | some resZ =>
                rcases resZ with ⟨qZ, wlZ, wrZ⟩
                have hqZ := hstop_root hw.readZero qZ wlZ wrZ hrunZ
                simp only [hrunZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackZ
                rcases hbackZ with ⟨hwlZ, hwrZ⟩
                subst hqZ; subst hwlZ; subst hwrZ
                have hfile_split :
                    registerBits (List.ofFn st.regs) [] =
                      registerBits pre (true :: false :: registerBits post []) := by
                  rw [hsplit, hrk, registerBits_append, registerBits_cons]
                  rfl
                have hB2 :
                    M.zstep ⟨some (hw.chainD (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                      ⟨false :: registerBits (List.ofFn st.regs) [], false,
                        List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                    ⟨some (hw.chainD (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                      ⟨registerBits pre (true :: false :: registerBits post []), false,
                        false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                  rw [hfile_split]
                  simp only [TM.zstep, hchD_top0, Zipper.step, Zipper.write, Zipper.move,
                    Zipper.moveLeft,
                    List.headD_cons, List.tail_cons, displacement]
                  have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                  rw [hsub]
                  exact ZConfig.ext rfl (by dsimp only; omega) rfl
                rcases zsteps_chainScan M hw.chainD (R + 1)
                    (fun j h1 h2 => (hchStep j h1 h2).2.2.1) (fun j h1 h2 =>
                      (hchStep j h1 h2).2.2.2)
                    pre (by omega) (false :: registerBits post [])
                    (false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))) true
                    (base - hw.winWidth - (n + 1 : ℕ) - 1) with ⟨kCh, _, hB3⟩
                rw [hchD0] at hB3
                -- 2 steps: `delBegin(1->1,L,delTest)` -> `delTest(0->0,R,retZ)`!
                have hC1 :
                    M.zsteps 2 ⟨some hw.delBegin,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length,
                      ⟨false :: registerBits post [], true,
                        (registerBits pre []).reverse ++
                          false :: false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++
                          ρ))⟩⟩ =
                    ⟨some hw.retZ,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length,
                      Zipper.withRightPrefix (false :: registerBits post [])
                        (true :: (registerBits pre []).reverse) false
                        (false :: true :: (List.replicate n true ++ (cRest :: rsRest ++ ρ)))⟩ :=
                          by
                  simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hdelB1, hdelT0,
                    Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
                    List.headD_cons, List.tail_cons, displacement, Zipper.withRightPrefix_cons,
                    List.replicate_succ, List.cons_append]
                  exact ZConfig.ext rfl (by dsimp only; omega) rfl
                -- `zsteps_decZeroReturn` returns right across `true :: (registerBits pre []).reverse` to
                -- `readZero`!
                have hsafe_z : SafeRight (true :: (registerBits pre []).reverse) :=
                  .cons_true (.registerBits_reverse pre)
                rcases zsteps_decZeroReturn M hw.retZ hw.delBegin hw.delTest hw.readZero
                    hretZ0 hretZ1 hdelB0 hdelB1 hdelT0 hsafe_z (false :: registerBits post [])
                    (List.replicate n true ++ (cRest :: rsRest ++ ρ)) true
                    (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length) with ⟨kRZ,
                      _, hC2⟩
                have hD := TM.zsteps_scanRight_replicate M hw.readZero true true (n + 1)
                  (false :: false :: registerBits (List.ofFn st.regs) [])
                  (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadZ1
                rcases twRun_sound M hw.winWidth base Lout ρ hw.atRoot f hrunZ with ⟨kR, hE⟩
                refine ⟨kG + ((n + 1) + (1 + (kCh + (2 + (kRZ + ((n + 1) + kR)))))), by omega,
                  n, ?_⟩
                rw [TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add,
                  TM.steps_add, TM.steps_add, TM.steps_add]
                rw [← TM.zsteps_toConfig, hzG', ← TM.zsteps_toConfig, hB1,
                  TM.steps_one, ← TM.zstep_toConfig, hB2, ← TM.zsteps_toConfig, hB3,
                  ← TM.zsteps_toConfig, hC1, ← TM.zsteps_toConfig, hC2]
                have hC2_to_D :
                    (⟨some hw.readZero,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length +
                        ((true :: (registerBits pre []).reverse).length : ℤ) + 2,
                      ⟨false :: false :: ((true :: (registerBits pre []).reverse).reverse ++
                        false :: registerBits post []),
                        true, List.replicate n true ++ (cRest :: rsRest ++ ρ)⟩⟩ : ZConfig N) =
                    ⟨some hw.readZero, base - hw.winWidth - (n : ℤ),
                      Zipper.withRightPrefix (false :: false :: registerBits (List.ofFn st.regs) [])
                        (List.replicate (n + 1) true) cRest (rsRest ++ ρ)⟩ := by
                  refine ZConfig.ext rfl ?_ ?_
                  · dsimp only; simp only [List.length_cons, List.length_reverse]; omega
                  · rw [hfile_split, registerBits_eq_append pre (true :: false :: registerBits post [])]
                    simp [List.replicate_succ, Zipper.withRightPrefix_cons]
                rw [hC2_to_D, ← TM.zsteps_toConfig, hD]
                have hD_to_E :
                    (⟨some hw.readZero, base - hw.winWidth - (n : ℤ) + ((n + 1 : ℕ) : ℤ),
                      ⟨List.replicate (n + 1) true ++
                        (false :: false :: registerBits (List.ofFn st.regs) []),
                        cRest, rsRest ++ ρ⟩⟩ : ZConfig N) =
                    ⟨some hw.readZero,
                      base + (([true] : List Bool).length : ℤ) - (hw.winWidth : ℤ),
                      ⟨[true] ++ Lout, cRest, rsRest ++ ρ⟩⟩ := by
                  refine ZConfig.ext rfl (by dsimp only; simp; omega) (Zipper.ext ?_ rfl rfl)
                  simp [Lout, List.replicate_succ, List.append_assoc]
                rw [hD_to_E, ← TM.zsteps_toConfig, hE]
                have hlenZ : (treeWinL hw.winWidth (sitePath zNxt)).length = hw.winWidth :=
                  treeWinL_length hw.winWidth (sitePath zNxt)
                congr 1
                simp [frameZConfig, Lout, hlenZ]
            | succ r =>
              cases hrunNZ : twRun M hw.atRoot f hw.readSuccess [true] (cRest :: rsRest) with
              | none => simp [hrunNZ] at hbackNZ
              | some resNZ =>
                rcases resNZ with ⟨qNZ, wlNZ, wrNZ⟩
                have hqNZ := hstop_root hw.readSuccess qNZ wlNZ wrNZ hrunNZ
                simp only [hrunNZ, frameIs, Bool.and_eq_true, beq_iff_eq] at hbackNZ
                rcases hbackNZ with ⟨hwlNZ, hwrNZ⟩
                subst hqNZ; subst hwlNZ; subst hwrNZ
                have hfile_split :
                    registerBits (List.ofFn st.regs) [] =
                      registerBits pre (true :: true :: (List.replicate r true ++
                        false :: registerBits post [])) := by
                  rw [hsplit, hrk, registerBits_append, registerBits_cons, List.replicate_succ,
                    List.replicate_succ]
                  dsimp only [pre, post]
                  simp
                have hB2 :
                    M.zstep ⟨some (hw.chainD (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                      ⟨false :: registerBits (List.ofFn st.regs) [], false,
                        List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                    ⟨some (hw.chainD (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                      ⟨registerBits pre (true :: true :: (List.replicate r true ++
                        false :: registerBits post [])), false,
                        false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                  rw [hfile_split]
                  simp only [TM.zstep, hchD_top0, Zipper.step, Zipper.write, Zipper.move,
                    Zipper.moveLeft,
                    List.headD_cons, List.tail_cons, displacement]
                  have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                  rw [hsub]
                  exact ZConfig.ext rfl (by dsimp only; omega) rfl
                rcases zsteps_chainScan M hw.chainD (R + 1)
                    (fun j h1 h2 => (hchStep j h1 h2).2.2.1) (fun j h1 h2 =>
                      (hchStep j h1 h2).2.2.2)
                    pre (by omega) (true :: (List.replicate r true ++ false :: registerBits post []))
                    (false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))) true
                    (base - hw.winWidth - (n + 1 : ℕ) - 1) with ⟨kCh, _, hB3⟩
                rw [hchD0] at hB3
                -- 2 steps: `delBegin(1->1,L,delTest)` -> `delTest(1->0,R,retS)`!
                have hC1 :
                    M.zsteps 2 ⟨some hw.delBegin,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length,
                      ⟨true :: (List.replicate r true ++ false :: registerBits post []), true,
                        (registerBits pre []).reverse ++
                          false :: false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++
                          ρ))⟩⟩ =
                    ⟨some hw.retS,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length,
                      Zipper.withRightPrefix (false :: (List.replicate r true ++
                        false :: registerBits post []))
                        (true :: (registerBits pre []).reverse) false
                        (false :: true :: (List.replicate n true ++ (cRest :: rsRest ++ ρ)))⟩ :=
                          by
                  simp only [TM.zsteps_succ, TM.zsteps_zero, TM.zstep, hdelB1, hdelT1,
                    Zipper.step, Zipper.write, Zipper.move, Zipper.moveLeft, Zipper.moveRight,
                    List.headD_cons, List.tail_cons, displacement, Zipper.withRightPrefix_cons,
                    List.replicate_succ, List.cons_append]
                  exact ZConfig.ext rfl (by dsimp only; omega) rfl
                -- `zsteps_bubbleZeroRight` bubbles the `0` hole across `true :: (registerBits pre
                -- []).reverse` to `readSuccess`!
                have hsafe_nz : SafeRight (true :: (registerBits pre []).reverse) :=
                  .cons_true (.registerBits_reverse pre)
                rcases zsteps_bubbleZeroRight M hw.retS hw.gateArith hw.copy1 hw.delTest
                  hw.readSuccess
                    hretS0 hretS1 hgate0 hgate1 hcopy1_0 hdelT1 hsafe_nz
                    (List.replicate r true ++ false :: registerBits post [])
                    (List.replicate n true ++ (cRest :: rsRest ++ ρ)) true
                    (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length) with ⟨kB,
                      _, hC2⟩
                have hupd := ofFn_updateReg st.regs kReg r
                have hnew_file :
                    (true :: (registerBits pre []).reverse).reverse ++ (List.replicate r true ++
                      false :: registerBits post []) =
                      registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg r)) [] := by
                  rw [hupd, registerBits_append, registerBits_cons, List.replicate_succ,
                    registerBits_eq_append (regPrefix st.regs kReg)
                      ((true :: List.replicate r true) ++
                        false :: registerBits (regSuffix st.regs kReg) [])]
                  dsimp only [pre, post]
                  simp
                have hD := TM.zsteps_scanRight_replicate M hw.readSuccess true true (n + 1)
                  (true :: false :: false :: registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg r)) [])
                  (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadS1
                let Lout' := List.replicate (n + 1) true ++ [false, false] ++
                  registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg r)) []
                rcases twRun_sound M hw.winWidth base Lout' ρ hw.atRoot f hrunNZ with ⟨kR, hE⟩
                refine ⟨kG + ((n + 1) + (1 + (kCh + (2 + (kB + ((n + 1) + kR)))))), by omega,
                  n + 1, ?_⟩
                rw [TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add,
                  TM.steps_add, TM.steps_add, TM.steps_add]
                rw [← TM.zsteps_toConfig, hzG', ← TM.zsteps_toConfig, hB1,
                  TM.steps_one, ← TM.zstep_toConfig, hB2, ← TM.zsteps_toConfig, hB3,
                  ← TM.zsteps_toConfig, hC1, ← TM.zsteps_toConfig, hC2]
                have hC2_to_D :
                    (⟨some hw.readSuccess,
                      base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length +
                        ((true :: (registerBits pre []).reverse).length : ℤ) + 2,
                      ⟨true :: false :: false :: ((true :: (registerBits pre []).reverse).reverse ++
                          (List.replicate r true ++ false :: registerBits post [])),
                        true, List.replicate n true ++ (cRest :: rsRest ++ ρ)⟩⟩ : ZConfig N) =
                    ⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ),
                      Zipper.withRightPrefix
                        (true :: false :: false :: registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg r))
                          [])
                        (List.replicate (n + 1) true) cRest (rsRest ++ ρ)⟩ := by
                  refine ZConfig.ext rfl ?_ ?_
                  · dsimp only; simp only [List.length_cons, List.length_reverse]; omega
                  · rw [hnew_file]; simp [List.replicate_succ, Zipper.withRightPrefix_cons]
                rw [hC2_to_D, ← TM.zsteps_toConfig, hD]
                have hD_to_E :
                    (⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ) + ((n + 1 : ℕ) : ℤ),
                      ⟨List.replicate (n + 1) true ++ (true :: false :: false ::
                          registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg r)) []),
                        cRest, rsRest ++ ρ⟩⟩ : ZConfig N) =
                    ⟨some hw.readSuccess,
                      base + (([true] : List Bool).length : ℤ) - (hw.winWidth : ℤ),
                      ⟨[true] ++ Lout', cRest, rsRest ++ ρ⟩⟩ := by
                  refine ZConfig.ext rfl (by dsimp only; simp; omega) (Zipper.ext ?_ rfl rfl)
                  dsimp only [Lout']
                  have h1 : List.replicate (n + 1) true ++
                    [true] = true :: List.replicate (n + 1) true := by
                    rw [← List.replicate_succ', List.replicate_succ]
                  calc List.replicate (n + 1) true ++
                    (true :: false :: false :: registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg r)) [])
                      = (List.replicate (n + 1) true ++ [true]) ++ ([false,
                        false] ++ registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg r)) []) := by
                          simp [List.append_assoc]
                    _ = [true] ++ (List.replicate (n + 1) true ++ [false,
                      false] ++ registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg r)) []) := by
                          rw [h1]; simp [List.append_assoc]
                rw [hD_to_E, ← TM.zsteps_toConfig, hE]
                have hlenNZ : (treeWinL hw.winWidth (sitePath nzNxt)).length = hw.winWidth :=
                  treeWinL_length hw.winWidth (sitePath nzNxt)
                simp [frameZConfig, Lout', hlenNZ]
  constructor
  · intro st c kReg nxt frame hsc
    obtain ⟨n, rfl⟩ := frame
    apply hw.reaches_frame M sitePath base ρ (s := st) ⟨n, rfl⟩
    change hw.checkTreeSite M f (fun _ => (.inc kReg nxt)) sitePath st.pc = true at hsc
    rw [checkTreeSite_eq] at hsc
    dsimp only at hsc
    let Lout := List.replicate n true ++ [false, false] ++ registerBits (List.ofFn st.regs) []
    have hlenW : (treeWinL hw.winWidth (sitePath st.pc)).length = hw.winWidth :=
      treeWinL_length hw.winWidth (sitePath st.pc)
    rw [hw.runAddress_eq M atGate (resumeGate M) (resumeGate_eq M) f (sitePath st.pc)] at hsc
    cases hrunG : twRun1 M atGate f hw.root
        (treeWinL hw.winWidth (sitePath st.pc)) (treeWinR hw.homeGuard (sitePath st.pc)) with
    | none => simp [hrunG] at hsc
    | some resG =>
      rcases resG with ⟨qG, wlG, wrG⟩
      simp only [hrunG, Bool.and_eq_true, decide_eq_true_eq] at hsc
      rcases hsc with ⟨hqG, hback⟩
      subst hqG
      -- `atGate` implies `wlG = []`!
      have hwlG : wlG = [] := by
        have hstop_at : ∀ f0 q0 wl0 wr0,
          twRun M atGate f0 q0 wl0 wr0 = some (hw.chainI (kReg.val + 2), wlG, wrG) →
            atGate (hw.chainI (kReg.val + 2)) wlG = true := by
          intro f0
          induction f0 with
          | zero => intro _ _ _ h; simp [twRun_zero] at h
          | succ f0 ih =>
            intro q0 wl0 wr0 h
            unfold twRun OpenTuring.Machine.ListWindow.run at h
            split at h
            · rename_i hs
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, _⟩
              exact hs
            · cases hst0 : twStep M q0 wl0 wr0 with
              | none => simp [hst0] at h
              | some res0 =>
                rcases res0 with ⟨oq, w1, r1⟩
                cases oq with
                | none => simp [hst0] at h
                | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
        unfold twRun1 OpenTuring.Machine.ListWindow.run1 at hrunG
        cases hst0 : twStep M hw.root (treeWinL hw.winWidth (sitePath st.pc))
            (treeWinR hw.homeGuard (sitePath st.pc)) with
        | none => simp [hst0] at hrunG
        | some res0 =>
          rcases res0 with ⟨oq, w1, r1⟩
          cases oq with
          | none => simp [hst0] at hrunG
          | some q1 =>
            simp only [hst0] at hrunG
            have hat := hstop_at f q1 w1 r1 hrunG
            simpa [atGate, List.isEmpty_iff] using hat
      subst hwlG
      -- Unpack `backTo`: `wrG = true :: rest` and `twRun M hw.atRoot f hw.readSuccess [true]
      -- rest` reaches `nxt`!
      unfold backTo at hback
      cases wrG with
      | nil => simp at hback
      | cons bG rest =>
        cases bG with
        | false => simp at hback
        | true =>
          dsimp only at hback
          rw [hw.runReturn_eq M f hw.readSuccess [true] rest] at hback
          cases hrunR : twRun M hw.atRoot f hw.readSuccess [true] rest with
          | none => simp [hrunR] at hback
          | some resR =>
            rcases resR with ⟨qR, wlR, wrR⟩
            simp only [hrunR, frameIs, Bool.and_eq_true, beq_iff_eq] at hback
            rcases hback with ⟨hwlR, hwrR⟩
            have hqR : qR = hw.root := by
              have hstop_at : ∀ f0 q0 wl0 wr0, twRun M hw.atRoot f0 q0 wl0 wr0 = some (qR, wlR,
                wrR) →
                  hw.atRoot qR wlR = true := by
                intro f0
                induction f0 with
                | zero => intro _ _ _ h; simp [twRun_zero] at h
                | succ f0 ih =>
                  intro q0 wl0 wr0 h
                  unfold twRun OpenTuring.Machine.ListWindow.run at h
                  split at h
                  · rename_i hs
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    exact hs
                  · cases hst0 : twStep M q0 wl0 wr0 with
                    | none => simp [hst0] at h
                    | some res0 =>
                      rcases res0 with ⟨oq, w1, r1⟩
                      cases oq with
                      | none => simp [hst0] at h
                      | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
              have hat := hstop_at f hw.readSuccess [true] rest hrunR
              simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
              exact hat.1
            subst hqR; subst hwlR; subst hwrR
            -- Notice `rest` must be non-empty (`rest = cRest :: rsRest`) because `wrR = treeWinR
            -- ...` is non-empty!
            cases hrest_eq : rest with
            | nil =>
              cases f with
              | zero => simp [twRun_zero] at hrunR
              | succ f' =>
                rw [hrest_eq] at hrunR
                unfold twRun OpenTuring.Machine.ListWindow.run at hrunR
                split at hrunR
                · simp [treeWinR] at hrunR
                · simp [OpenTuring.Machine.ListWindow.step] at hrunR
            | cons cRest rsRest =>
              rw [hrest_eq] at hrunG hrunR
              -- Step A: window walk from root to left edge `wl = []` in `chainI (kReg + 2)`
              rcases twRun1_sound M hw.winWidth base Lout ρ atGate f hrunG with ⟨kG, hkGpos, hzG⟩
              -- Split registers at `kReg`
              let pre := regPrefix st.regs kReg
              let post := regSuffix st.regs kReg
              let v := st.regs kReg
              have hpre_len : pre.length = kReg.val := regPrefix_length st.regs kReg
              have hsplit := ofFn_split st.regs kReg
              have hupd := ofFn_updateReg st.regs kReg (v + 1)
              have hfile_split :
                  registerBits (List.ofFn st.regs) [] =
                    registerBits pre (true :: (List.replicate v true ++ false :: registerBits post [])) := by
                rw [hsplit, registerBits_append, registerBits_cons, List.replicate_succ, List.cons_append]
              -- Step B1: `chainI (kReg + 2)` scans left across `n + 1` `true`s (`cell 0` + `1^n`)
              -- onto `0_g1`
              have hk_bound : kReg.val + 2 ≤ R + 1 := by omega
              have hchI_top1 := (hchStep (kReg.val + 2) (by omega) hk_bound).2.1
              have hchI_top0 := (hchStep (kReg.val + 2) (by omega) hk_bound).1
              have hB1 :=
                TM.zsteps_scanLeft_replicate M (hw.chainI (kReg.val + 2)) true true (n + 1)
                (cRest :: rsRest ++ ρ) (false :: registerBits (List.ofFn st.regs) []) false
                (base - (hw.winWidth : ℤ)) hchI_top1
              -- Step B2: cross `0_g1` (`chainI (kReg + 2) -> chainI (kReg + 1)`)
              have hB2 :
                  M.zstep ⟨some (hw.chainI (kReg.val + 2)), base - hw.winWidth - (n + 1 : ℕ),
                    ⟨false :: registerBits (List.ofFn st.regs) [], false,
                      List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ)⟩⟩ =
                  ⟨some (hw.chainI (pre.length + 1)), base - hw.winWidth - (n + 1 : ℕ) - 1,
                    ⟨registerBits pre (true :: (List.replicate v true ++ false :: registerBits post [])), false,
                      false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))⟩⟩ := by
                rw [hfile_split]
                simp only [TM.zstep, hchI_top0, Zipper.step, Zipper.write, Zipper.move,
                  Zipper.moveLeft,
                  List.headD_cons, List.tail_cons, displacement]
                have hsub : kReg.val + 2 - 1 = pre.length + 1 := by omega
                rw [hsub]
                exact ZConfig.ext rfl (by dsimp only; omega) rfl
              -- Step B3: `zsteps_chainScan` crosses `0_g2` and `pre` to land in `copy0` on first
              -- `1` of `v`!
              rcases zsteps_chainScan M hw.chainI (R + 1)
                  (fun j h1 h2 => (hchStep j h1 h2).1) (fun j h1 h2 => (hchStep j h1 h2).2.1)
                  pre (by omega) (List.replicate v true ++ false :: registerBits post [])
                  (false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++ ρ))) true
                  (base - hw.winWidth - (n + 1 : ℕ) - 1) with ⟨kCh, _, hB3⟩
              rw [hchI0] at hB3
              -- Step C1: `copy0` scans left `v + 1` `true`s and crosses separator `false` into
              -- `copy1`!
              have hC1a := TM.zsteps_scanLeft_replicate M hw.copy0 true true (v + 1)
                ((registerBits pre []).reverse ++ false :: false :: (List.replicate (n + 1) true ++
                  (cRest :: rsRest ++ ρ)))
                (registerBits post []) false
                (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length) hcopy0_1
              have hC1b :
                  M.zstep ⟨some hw.copy0,
                    base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length -
                      (v + 1 : ℕ),
                    ⟨registerBits post [], false,
                      List.replicate (v + 1) true ++
                        ((registerBits pre []).reverse ++
                          false :: false :: (List.replicate (n + 1) true ++ (cRest :: rsRest ++
                          ρ)))⟩⟩ =
                  ⟨some hw.copy1,
                    base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length -
                      (v + 1 : ℕ) - 1,
                    ⟨(registerBits post []).tail, (registerBits post []).headD false,
                      true :: ((List.replicate (v + 1) true ++ (registerBits pre []).reverse) ++
                        false :: false :: true :: (List.replicate n true ++ (cRest :: rsRest ++
                          ρ)))⟩⟩ := by
                simp only [TM.zstep, hcopy0_0, Zipper.step, Zipper.write, Zipper.move,
                  Zipper.moveLeft,
                  displacement, List.replicate_succ, List.cons_append, List.append_assoc]
                exact ZConfig.ext rfl (by dsimp only; omega) rfl
              -- Step C2: `zsteps_copyShiftAndReturn` shifts `post` left and bubbles back to
              -- `readSuccess`!
              have hsafe_inc : SafeRight (List.replicate (v + 1) true ++
                (registerBits pre []).reverse) :=
                .prepend_replicate_true (v + 1) (.registerBits_reverse pre)
              rcases zsteps_copyShiftAndReturn M hw.copy0 hw.copy1 hw.delTest hw.retS hw.gateArith
                hw.readSuccess
                  hcopy0_0 hcopy0_1 hcopy1_0 hcopy1_1 hdelT1 hretS0 hretS1 hgate0 hgate1
                  post hsafe_inc (List.replicate n true ++ (cRest :: rsRest ++ ρ)) true
                  (base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length -
                    (v + 1 : ℕ) - 1) with
                ⟨kCS, _, hC2⟩
              -- Step D: `readSuccess` scans right across `n + 1` `true`s to cell 1 of window (`wl
              -- = [true]`)!
              have hnew_file :
                  (List.replicate (v + 1) true ++ (registerBits pre []).reverse).reverse ++ [true,
                    false] ++ registerBits post [] =
                    registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg (v + 1))) [] := by
                rw [hupd, registerBits_append, registerBits_cons,
                  registerBits_eq_append (regPrefix st.regs kReg)
                    (List.replicate (v + 1 + 1) true ++
                      false :: registerBits (regSuffix st.regs kReg) []),
                  List.replicate_succ' (n := v + 1)]
                dsimp only [pre, post]
                simp
              have hD := TM.zsteps_scanRight_replicate M hw.readSuccess true true (n + 1)
                (true :: false :: false :: registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg (v + 1))) [])
                (rsRest ++ ρ) cRest (base - hw.winWidth - (n : ℤ)) hreadS1
              -- Step E: window return from `[true]` to `nxt` root with new padding `n + 1`!
              let Lout' := List.replicate (n + 1) true ++ [false, false] ++
                registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg (v + 1))) []
              rcases twRun_sound M hw.winWidth base Lout' ρ hw.atRoot f hrunR with ⟨kR, hE⟩
              -- Chain A + B1 + B2 + B3 + C1a + C1b + C2 + D + E!
              refine ⟨kG + ((n + 1) + (1 + (kCh + ((v + 1) + (1 + (kCS + ((n + 1) + kR))))))),
                by omega, n + 1, ?_⟩
              rw [TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add,
                TM.steps_add, TM.steps_add, TM.steps_add, TM.steps_add]
              rw [← TM.zsteps_toConfig]
              have hzG' : M.zsteps kG (hw.frameZConfig sitePath base ρ st.pc st.regs n) =
                  ⟨some (hw.chainI (kReg.val + 2)), base - (hw.winWidth : ℤ),
                    Zipper.withLeftPrefix (cRest :: rsRest ++
                      ρ) (List.replicate (n + 1) true) false
                      (false :: registerBits (List.ofFn st.regs) [])⟩ := by
                have hzG0 : M.zsteps kG (hw.frameZConfig sitePath base ρ st.pc st.regs n) =
                    ⟨some (hw.chainI (kReg.val + 2)), base + (0 : ℤ) - (hw.winWidth : ℤ),
                      ⟨Lout, true, cRest :: (rsRest ++ ρ)⟩⟩ := by
                  simpa [frameZConfig, Lout, hlenW, List.append_assoc] using hzG
                rw [hzG0]
                exact ZConfig.ext rfl (by dsimp only; omega)
                  (by
                    simp [Lout, List.replicate_succ, Zipper.withLeftPrefix_cons,
                      List.append_assoc])
              rw [hzG', ← TM.zsteps_toConfig, hB1, ← TM.zsteps_toConfig, TM.zsteps_one, hB2,
                ← TM.zsteps_toConfig, hB3]
              have hC1_rew :
                  (⟨some hw.copy0,
                    base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length,
                    ⟨List.replicate v true ++ false :: registerBits post [], true,
                      (registerBits pre []).reverse ++ false :: false :: (List.replicate (n + 1) true ++
                        (cRest :: rsRest ++ ρ))⟩⟩ : ZConfig N) =
                  ⟨some hw.copy0,
                    base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length,
                    Zipper.withLeftPrefix
                      ((registerBits pre []).reverse ++ false :: false :: (List.replicate (n + 1) true ++
                        (cRest :: rsRest ++ ρ)))
                      (List.replicate (v + 1) true) false (registerBits post [])⟩ := by
                simp [List.replicate_succ, Zipper.withLeftPrefix_cons]
              rw [hC1_rew, ← TM.zsteps_toConfig, hC1a, ← TM.zsteps_toConfig, TM.zsteps_one, hC1b,
                ← TM.zsteps_toConfig, hC2]
              have hC2_to_D :
                  (⟨some hw.readSuccess,
                    base - hw.winWidth - (n + 1 : ℕ) - 1 - 1 - (registerBits pre []).length -
                      (v + 1 : ℕ) - 1 +
                      ((List.replicate (v + 1) true ++ (registerBits pre []).reverse).length : ℤ) + 4,
                    ⟨true :: false :: false ::
                      ((List.replicate (v + 1) true ++ (registerBits pre []).reverse).reverse ++ [true,
                        false] ++ registerBits post []),
                      true, List.replicate n true ++ (cRest :: rsRest ++ ρ)⟩⟩ : ZConfig N) =
                  ⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ),
                    Zipper.withRightPrefix
                      (true :: false :: false :: registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg (v +
                        1))) [])
                      (List.replicate (n + 1) true) cRest (rsRest ++ ρ)⟩ := by
                refine ZConfig.ext rfl ?_
                  (by rw [hnew_file]; simp [List.replicate_succ, Zipper.withRightPrefix_cons])
                dsimp only
                simp only [List.length_append, List.length_replicate, List.length_reverse]
                omega
              rw [hC2_to_D, ← TM.zsteps_toConfig, hD]
              have hD_to_E :
                  (⟨some hw.readSuccess, base - hw.winWidth - (n : ℤ) + ((n + 1 : ℕ) : ℤ),
                    ⟨List.replicate (n + 1) true ++ (true :: false :: false ::
                        registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg (v + 1))) []),
                      cRest, rsRest ++ ρ⟩⟩ : ZConfig N) =
                  ⟨some hw.readSuccess,
                    base + (([true] : List Bool).length : ℤ) - (hw.winWidth : ℤ),
                    ⟨[true] ++ Lout', cRest, rsRest ++ ρ⟩⟩ := by
                refine ZConfig.ext rfl (by dsimp only; simp; omega) (Zipper.ext ?_ rfl rfl)
                dsimp only [Lout']
                have h1 : List.replicate (n + 1) true ++
                  [true] = true :: List.replicate (n + 1) true := by
                  rw [← List.replicate_succ', List.replicate_succ]
                calc List.replicate (n + 1) true ++
                  (true :: false :: false :: registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg (v +
                  1))) [])
                    = (List.replicate (n + 1) true ++ [true]) ++ ([false,
                      false] ++ registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg (v + 1))) []) := by
                        simp [List.append_assoc]
                  _ = [true] ++ (List.replicate (n + 1) true ++ [false,
                    false] ++ registerBits (List.ofFn (OpenTuring.Store.set st.regs kReg (v + 1))) []) := by
                        rw [h1]; simp [List.append_assoc]
              rw [hD_to_E, ← TM.zsteps_toConfig, hE]
              have hlenN : (treeWinL hw.winWidth (sitePath nxt)).length = hw.winWidth :=
                treeWinL_length hw.winWidth (sitePath nxt)
              simp [frameZConfig, Lout', hlenN, v]
  · intro st c kReg zNxt nzNxt frame hsc value
    obtain ⟨n, rfl⟩ := frame
    apply hw.reaches_frame M sitePath base ρ (s := st) ⟨n, rfl⟩
    simpa only [value] using decSound st kReg zNxt nzNxt n hsc
  · intro st c kReg zNxt nzNxt v frame hsc value
    obtain ⟨n, rfl⟩ := frame
    apply hw.reaches_frame M sitePath base ρ (s := st) ⟨n, rfl⟩
    simpa only [value] using decSound st kReg zNxt nzNxt n hsc
  · intro st c tgt frame hsc
    obtain ⟨n, rfl⟩ := frame
    apply hw.reaches_frame M sitePath base ρ (s := st) ⟨n, rfl⟩
    change hw.checkTreeSite M f (fun _ => (.jmp tgt)) sitePath st.pc = true at hsc
    rw [checkTreeSite_eq] at hsc
    dsimp only at hsc
    let Lout := List.replicate n true ++ [false, false] ++ registerBits (List.ofFn st.regs) []
    have hlenW : (treeWinL hw.winWidth (sitePath st.pc)).length = hw.winWidth :=
      treeWinL_length hw.winWidth (sitePath st.pc)
    rw [hw.runAddress_eq M hw.atRoot (twRun M hw.atRoot) rfl f (sitePath st.pc)] at hsc
    cases hrun : twRun1 M hw.atRoot f hw.root
        (treeWinL hw.winWidth (sitePath st.pc)) (treeWinR hw.homeGuard (sitePath st.pc)) with
    | none => simp [hrun] at hsc
    | some res =>
      rcases res with ⟨qOut, wl', wr'⟩
      simp only [hrun, frameIs, Bool.and_eq_true, beq_iff_eq] at hsc
      rcases hsc with ⟨hwl', hwr'⟩
      -- Notice `twRun1` stopped at `atRoot`, so `qOut = hw.root`!
      have hqOut : qOut = hw.root := by
        have hstop_at : ∀ f0 q0 wl0 wr0, twRun M hw.atRoot f0 q0 wl0 wr0 = some (qOut, wl', wr') →
            hw.atRoot qOut wl' = true := by
          intro f0
          induction f0 with
          | zero => intro _ _ _ h; simp [twRun_zero] at h
          | succ f0 ih =>
            intro q0 wl0 wr0 h
            unfold twRun OpenTuring.Machine.ListWindow.run at h
            split at h
            · rename_i hs
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact hs
            · cases hst0 : twStep M q0 wl0 wr0 with
              | none => simp [hst0] at h
              | some res0 =>
                rcases res0 with ⟨oq, w1, r1⟩
                cases oq with
                | none => simp [hst0] at h
                | some q1 => simp only [hst0] at h; exact ih q1 w1 r1 h
        unfold twRun1 OpenTuring.Machine.ListWindow.run1 at hrun
        cases hst0 : twStep M hw.root (treeWinL hw.winWidth (sitePath st.pc))
            (treeWinR hw.homeGuard (sitePath st.pc)) with
        | none => simp [hst0] at hrun
        | some res0 =>
          rcases res0 with ⟨oq, w1, r1⟩
          cases oq with
          | none => simp [hst0] at hrun
          | some q1 =>
            simp only [hst0] at hrun
            have hat := hstop_at f q1 w1 r1 hrun
            simp only [atRoot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hat
            exact hat.1
      subst hqOut; subst hwl'; subst hwr'
      rcases twRun1_sound M hw.winWidth base Lout ρ hw.atRoot f hrun with ⟨k, hkpos, hzk⟩
      have hlenT : (treeWinL hw.winWidth (sitePath tgt)).length = hw.winWidth :=
        treeWinL_length hw.winWidth (sitePath tgt)
      refine ⟨k, hkpos, n, ?_⟩
      rw [← TM.zsteps_toConfig]
      congr 1
      simpa [frameZConfig, Lout, hlenW, hlenT, List.append_assoc] using hzk
  · intro st c frame hsc
    apply (haltsFrom_iff_partial M c (hw.frame_active sitePath base ρ frame)).mp
    obtain ⟨n, rfl⟩ := frame
    change hw.checkTreeSite M f (fun _ => .halt) sitePath st.pc = true at hsc
    rw [checkTreeSite_eq] at hsc
    dsimp only at hsc
    rw [TM.haltsFrom_toConfig_iff]
    have hH := twRunHalt_sound M hw.winWidth base
      (List.replicate n true ++ [false, false] ++ registerBits (List.ofFn st.regs) []) ρ f hsc
    have hlenW : (treeWinL hw.winWidth (sitePath st.pc)).length = hw.winWidth :=
      treeWinL_length hw.winWidth (sitePath st.pc)
    simpa [frameZConfig, hlenW, List.append_assoc] using hH

/-- The decoder realizes the native register program from every checked frame. -/
theorem haltsFrom_iff_halts_live {N R P : Nat} (M : TM N) (hw : LeftShiftArithHW N R)
    (f : Nat) (prog : Program (Fin R) (Fin P)) (sitePath : Fin P → List Bool)
    (live : Fin P → Bool) (base : Int) (ρ : List Bool)
    (hhw : hw.checkArithHW M = true)
    (checked : ∀ pc, (hw.decoderChecks M f sitePath).checkLiveSite prog live pc = true)
    (s : State (Fin R) (Fin P)) (hstart : live s.pc = true) (n : Nat) :
    M.HaltsFrom (hw.frameZConfig sitePath base ρ s.pc s.regs n).toConfig ↔
      OpenTuring.PartialRun.Halts (OpenTuring.RegisterMachine.step prog) s := by
  have frame : hw.Rep sitePath base ρ s
      (hw.frameZConfig sitePath base ρ s.pc s.regs n).toConfig := ⟨n, rfl⟩
  have simulation := (hw.decoderChecks M f sitePath).segmentSimulation prog live checked
    (hw.decoder_sound M f sitePath base ρ hhw)
  rw [haltsFrom_iff_partial M _ (hw.frame_active sitePath base ρ frame),
    simulation.halts_iff ⟨hstart, frame⟩]

end LeftShiftArithHW

end OpenTuring.RegisterMachine.UnaryDecoder
