/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Calculus.CGB2.Codes
public import OpenTuring.ClassicalProof.Named.Hilbert

/-! A Cantor-coordinate involution between the native and named Hilbert code conventions,
preserving derivability. -/

open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.ClassicalProof.CGB2Iso

open OpenTuring.ClassicalProof.Named

private theorem left_le_cI_calc (a b : Nat) : a ≤ OpenTuring.Calculus.CGB2.cI a b := by
  unfold OpenTuring.Calculus.CGB2.cI
  have := OpenTuring.Encoding.Pairing.Cantor.right_le b a; omega

private theorem right_le_cI_calc (a b : Nat) : b ≤ OpenTuring.Calculus.CGB2.cI a b := by
  unfold OpenTuring.Calculus.CGB2.cI
  have := OpenTuring.Encoding.Pairing.Cantor.left_le b a; omega

private theorem left_le_cI_logic (a b : Nat) : a ≤ cI a b := by
  unfold cI; have := Cantor.left_le a b; omega

private theorem right_le_cI_logic (a b : Nat) : b ≤ cI a b := by
  unfold cI; have := Cantor.right_le a b; omega

/-! ## 1. Self-Contained Unconstrained `cAxA7` in BOTH `CGB2.CGB2Proof` and `Named.CGB2Proof` -/

private theorem sw_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v2)
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v2 v0)
      (OpenTuring.Calculus.CGB2.cI v3 v0))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem sw_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI v2 v1))
      (OpenTuring.Calculus.CGB2.cI v1 v3)) (OpenTuring.Calculus.CGB2.cI v4
      (OpenTuring.Calculus.CGB2.cI v1 v3))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI v1 v3) v0 (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI v2 v1)) v4
    (Nat.le_trans (left_le_cI_calc v0 v1) (left_le_cI_calc _ _))) (sw_luk1 v1 v3 v0 v2 h0)

private theorem sw_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI v1 v2)) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v3 v1) (OpenTuring.Calculus.CGB2.cI v4 v1)))
      (OpenTuring.Calculus.CGB2.cI v5 (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v3 v1)
      (OpenTuring.Calculus.CGB2.cI v4 v1)))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v3 v1)
    (OpenTuring.Calculus.CGB2.cI v4 v1)) (OpenTuring.Calculus.CGB2.cI v1 v2)
    (OpenTuring.Calculus.CGB2.cI v0 (OpenTuring.Calculus.CGB2.cI v1 v2)) v5
    (right_le_cI_calc v0 (OpenTuring.Calculus.CGB2.cI v1 v2))) (sw_luk2 v3 v1 v4 v2 v0 h0)

private theorem sw_luk4 (v0 v1 v2 v3 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v2) v1)
      (OpenTuring.Calculus.CGB2.cI v3 v1))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk3 (OpenTuring.Calculus.CGB2.cI v1 0) v1 v2
    (OpenTuring.Calculus.CGB2.cI v1 v2) v3 v0 (right_le_cI_calc v1 v2))
    (sw_luk1 v1 0 (OpenTuring.Calculus.CGB2.cI v1 v2) v3 (Nat.zero_le _))

private theorem sw_luk5 (v0 v1 v2 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v0)
      (OpenTuring.Calculus.CGB2.cI v2 v0)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk4 0 v0 v1 v2) OpenTuring.Calculus.CGB2.CGB2Proof.ax0

private theorem sw_luk6 (v0 v1 v2 v3 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1)
      (OpenTuring.Calculus.CGB2.cI v1 v2)) (OpenTuring.Calculus.CGB2.cI v3
      (OpenTuring.Calculus.CGB2.cI v1 v2))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI v1 v2) v1
    (OpenTuring.Calculus.CGB2.cI v0 v1) v3 (right_le_cI_calc v0 v1)) (sw_luk5 v1 v2 v0)

private theorem sw_luk7 (v0 v1 v2 v3 v4 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI v1 v2)) (OpenTuring.Calculus.CGB2.cI v3 v1))
      (OpenTuring.Calculus.CGB2.cI v4 (OpenTuring.Calculus.CGB2.cI v3 v1))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI v3 v1)
    (OpenTuring.Calculus.CGB2.cI v1 v2) (OpenTuring.Calculus.CGB2.cI v0
    (OpenTuring.Calculus.CGB2.cI v1 v2)) v4
    (right_le_cI_calc v0 (OpenTuring.Calculus.CGB2.cI v1 v2))) (sw_luk6 v3 v1 v2 v0)

private theorem sw_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI v1 v2)) (OpenTuring.Calculus.CGB2.cI v3
      (OpenTuring.Calculus.CGB2.cI v2 v4))) (OpenTuring.Calculus.CGB2.cI v5
      (OpenTuring.Calculus.CGB2.cI v3 (OpenTuring.Calculus.CGB2.cI v2 v4)))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI v3 (OpenTuring.Calculus.CGB2.cI v2 v4))
    (OpenTuring.Calculus.CGB2.cI v1 v2) (OpenTuring.Calculus.CGB2.cI v0
    (OpenTuring.Calculus.CGB2.cI v1 v2)) v5
    (right_le_cI_calc v0 (OpenTuring.Calculus.CGB2.cI v1 v2))) (sw_luk7 v3 v2 v4 v1 v0)

private theorem sw_luk9 (v0 v1 v2 v3 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v2) v3)
      (OpenTuring.Calculus.CGB2.cI v2 v3))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk8 (OpenTuring.Calculus.CGB2.cI v3 0) v1 v2 (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v1 v2) v3) v3 v0)
    (sw_luk1 v3 0 (OpenTuring.Calculus.CGB2.cI v1 v2) v2 (Nat.zero_le _))

private theorem sw_luk10 (v0 v1 v2 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v2)
      (OpenTuring.Calculus.CGB2.cI v1 v2)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk9 0 v0 v1 v2) OpenTuring.Calculus.CGB2.CGB2Proof.ax0

private theorem sw_luk11 (v0 v1 v2 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1)
      (OpenTuring.Calculus.CGB2.cI v2 v1))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk10 (OpenTuring.Calculus.CGB2.cI v1 0) v0 (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI v2 v1)))
    (sw_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem sw_luk12 (v0 v1 v2 v3 v4 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v2)
      (OpenTuring.Calculus.CGB2.cI v3 v2)) v0)
      (OpenTuring.Calculus.CGB2.cI v4 v0)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 v0 v1 (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v0 v1) v2) (OpenTuring.Calculus.CGB2.cI v3 v2))
    v4
    (Nat.le_trans (Nat.le_trans (right_le_cI_calc v0 v1) (left_le_cI_calc _ _))
      (left_le_cI_calc _ _)))
    (sw_luk11 (OpenTuring.Calculus.CGB2.cI v0 v1) v2 v3)

private theorem sw_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1)
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v2) v3)
      (OpenTuring.Calculus.CGB2.cI v4 v3))) (OpenTuring.Calculus.CGB2.cI v5
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v2) v3)
      (OpenTuring.Calculus.CGB2.cI v4 v3)))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v1 v2) v3) (OpenTuring.Calculus.CGB2.cI v4 v3))
    v1 (OpenTuring.Calculus.CGB2.cI v0 v1) v5
    (right_le_cI_calc v0 v1)) (sw_luk12 v1 v2 v3 v4 v0)

private theorem sw_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v2) v3)
      (OpenTuring.Calculus.CGB2.cI v4 v3))) (OpenTuring.Calculus.CGB2.cI v5 v1))
      (OpenTuring.Calculus.CGB2.cI v6 (OpenTuring.Calculus.CGB2.cI v5 v1))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI v5 v1) (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v1 v2) v3)
    (OpenTuring.Calculus.CGB2.cI v4 v3))
    (OpenTuring.Calculus.CGB2.cI v0 (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v1 v2) v3)
      (OpenTuring.Calculus.CGB2.cI v4 v3))) v6
    (right_le_cI_calc v0 _)) (sw_luk13 v5 v1 v2 v3 v4 v0)

private theorem sw_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI v1 v2)) (OpenTuring.Calculus.CGB2.cI v3
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v2 v4) v5)
      (OpenTuring.Calculus.CGB2.cI v6 v5))))
      (OpenTuring.Calculus.CGB2.cI v7 (OpenTuring.Calculus.CGB2.cI v3
        (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
        (OpenTuring.Calculus.CGB2.cI v2 v4) v5)
        (OpenTuring.Calculus.CGB2.cI v6 v5))))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI v3 (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v2 v4) v5)
    (OpenTuring.Calculus.CGB2.cI v6 v5))) (OpenTuring.Calculus.CGB2.cI v1 v2)
    (OpenTuring.Calculus.CGB2.cI v0 (OpenTuring.Calculus.CGB2.cI v1 v2)) v7
      (right_le_cI_calc v0 (OpenTuring.Calculus.CGB2.cI v1 v2)))
      (sw_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem sw_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v2) (OpenTuring.Calculus.CGB2.cI v3 v4))
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v2 v5) v4)
      (OpenTuring.Calculus.CGB2.cI v3 v4)))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk15 (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v3 v4) 0)
    v1 v2 (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v1 v2)
    (OpenTuring.Calculus.CGB2.cI v3 v4)) v5 v4 v3 v0)
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI v3 v4) 0
      (OpenTuring.Calculus.CGB2.cI v1 v2) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v2 v5) v4) (Nat.zero_le _))

private theorem sw_luk17 (v0 v1 v2 v3 v4 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1)
      (OpenTuring.Calculus.CGB2.cI v2 v3)) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v1 v4) v3)
      (OpenTuring.Calculus.CGB2.cI v2 v3))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk16 0 v0 v1 v2 v3 v4) OpenTuring.Calculus.CGB2.CGB2Proof.ax0

private theorem sw_luk18 (v0 v1 v2 v3 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1)
      (OpenTuring.Calculus.CGB2.cI v2 v3)) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v3) (OpenTuring.Calculus.CGB2.cI v2 v3))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk17 (OpenTuring.Calculus.CGB2.cI v3 0) v0
    (OpenTuring.Calculus.CGB2.cI v0 v3) (OpenTuring.Calculus.CGB2.cI v2 v3) v1)
    (sw_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem sw_luk19 (v0 v1 v2 v3 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 (OpenTuring.Calculus.CGB2.cI v1 v2))
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v3) v2)
      (OpenTuring.Calculus.CGB2.cI v1 v2))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk18 v0 v3 (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v0 v3) v2) (OpenTuring.Calculus.CGB2.cI v1 v2))
    (sw_luk11 (OpenTuring.Calculus.CGB2.cI v0 v3) v2 v1)

private theorem sw_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v2) v3)
      (OpenTuring.Calculus.CGB2.cI v4 v0)) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v2 v0) (OpenTuring.Calculus.CGB2.cI v4 v0))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk19 (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v2)
    (OpenTuring.Calculus.CGB2.cI v2 v0) (OpenTuring.Calculus.CGB2.cI v4 v0) v3)
    (sw_luk1 v0 v1 v2 v4 h0)

private theorem sw_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI v2 v1))
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v3) v0) v4))
      (OpenTuring.Calculus.CGB2.cI v5 (OpenTuring.Calculus.CGB2.cI
        (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v1 v3) v0)
        v4))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk1 (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v1 v3) v0) v4)
    (OpenTuring.Calculus.CGB2.cI v2 v1) (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI v2 v1)) v5
    (right_le_cI_calc (OpenTuring.Calculus.CGB2.cI v0 v1)
      (OpenTuring.Calculus.CGB2.cI v2 v1))) (sw_luk20 v1 v3 v0 v4 v2 h0)

private theorem sw_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤
    OpenTuring.Calculus.CGB2.cI v4 v2) (h1 : v5 ≤ v4) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI v0
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v1 v2) v3)
      (OpenTuring.Calculus.CGB2.cI v4 v2)) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v2 v5) v4)
      (OpenTuring.Calculus.CGB2.cI v1 v2)))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk21 (OpenTuring.Calculus.CGB2.cI v4 v2)
    (OpenTuring.Calculus.CGB2.cI v1 v2) (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v2 v5) v4) v3
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v2 v5) v4) (OpenTuring.Calculus.CGB2.cI v1 v2))
      v0 h0)
    (sw_luk21 v4 v2 v1 v5 (OpenTuring.Calculus.CGB2.cI v1 v2)
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v2) v3) (OpenTuring.Calculus.CGB2.cI v4 v2))
      h1)

private theorem sw_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤
    OpenTuring.Calculus.CGB2.cI v3 v1) (h1 : v4 ≤ v3) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v1) v2) (OpenTuring.Calculus.CGB2.cI v3 v1))
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v4) v3)
      (OpenTuring.Calculus.CGB2.cI v0 v1))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk22 0 v0 v1 v2 v3 v4 h0 h1) OpenTuring.Calculus.CGB2.CGB2Proof.ax0

private theorem sw_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v1) v2) (OpenTuring.Calculus.CGB2.cI v3 v1))
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v1 v4) v0)
      (OpenTuring.Calculus.CGB2.cI v3 v1))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk17 (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v3 v1) 0)
    (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v1 v4) v0) (OpenTuring.Calculus.CGB2.cI v3 v1)
    v2)
    (sw_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem sw_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v1) v2) v3) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v3 v1) (OpenTuring.Calculus.CGB2.cI v0 v1))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk24 v3 (OpenTuring.Calculus.CGB2.cI v0 v1)
    (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI v3 v1) v2 h0)
    (sw_luk18 v3 (OpenTuring.Calculus.CGB2.cI v0 v1) v0 v1)

private theorem sw_luk26 (v0 v1 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI v0
    (OpenTuring.Calculus.CGB2.cI v1 v1)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk6 (OpenTuring.Calculus.CGB2.cI v1 0) v1 v1 v0) (sw_luk5 v1 0 v1)

private theorem sw_cId (a : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI a a) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk26 0 a) OpenTuring.Calculus.CGB2.CGB2Proof.ax0

private theorem sw_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v2)
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v2 v0) v0)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk24 v2 v0 v0 (OpenTuring.Calculus.CGB2.cI v2 v0) v1 h0)
    (sw_cId (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v2 v0) v0))

private theorem sw_luk29 (v0 v1 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI v0
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v1)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk10 (OpenTuring.Calculus.CGB2.cI v1 0) v0 (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v0 v1) v1)) (sw_luk28 v1 0 v0 (Nat.zero_le _))

private theorem sw_luk30 (v0 v1 v2 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v2) v1) v1)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk18 v0 v2 (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI v0 v2) v1) v1)
    (sw_luk29 (OpenTuring.Calculus.CGB2.cI v0 v2) v1)

private theorem sw_luk31 (v0 v1 v2 v3 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v1) v2) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v3) v1) v1))
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v3) v1) v1)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk30 (OpenTuring.Calculus.CGB2.cI v0 v1) (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v3) v1) v1) v2)
    (sw_luk30 v0 v1 v3)

private theorem sw_luk32 (v0 v1 v2 v3 : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v2) v2) v3)
      (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v2) v3)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk25 (OpenTuring.Calculus.CGB2.cI v0 v2) v3 (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI v0 v1) v2) v2)
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI v0 v1) v2) v2) (Nat.le_refl _)) (sw_luk31 v0 v2 v3 v1)

private theorem sw_cB (a b c : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI a b) (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI b c) (OpenTuring.Calculus.CGB2.cI a c))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk32 a c b (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI b c)
    (OpenTuring.Calculus.CGB2.cI a c))) (sw_luk25 a c b b (Nat.le_refl _))

private theorem sw_cPeirce (a b : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI a b) a) a) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp (sw_luk30 a a b) (sw_cId a)

private theorem sw_cK (a b : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI a
    (OpenTuring.Calculus.CGB2.cI b a)) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_luk10 (OpenTuring.Calculus.CGB2.cI 0 b) a
    (OpenTuring.Calculus.CGB2.cI b a)) (sw_luk10 0 b a)

private theorem sw_cComp {a b c : Nat} (hab : OpenTuring.Calculus.CGB2.CGB2Proof
    (OpenTuring.Calculus.CGB2.cI a b)) (hbc : OpenTuring.Calculus.CGB2.CGB2Proof
    (OpenTuring.Calculus.CGB2.cI b c)) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI a c) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp (OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_cB a b c) hab) hbc

private theorem sw_cSwap (a b c : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI a (OpenTuring.Calculus.CGB2.cI b c))
    (OpenTuring.Calculus.CGB2.cI b (OpenTuring.Calculus.CGB2.cI a c))) :=
  sw_cComp (sw_cB a (OpenTuring.Calculus.CGB2.cI b c) c)
    (OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_cB b (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI b c) c)
    (OpenTuring.Calculus.CGB2.cI a c)) (sw_luk29 b c))

private theorem sw_cB' (a b c : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI b c) (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI a b) (OpenTuring.Calculus.CGB2.cI a c))) :=
  OpenTuring.Calculus.CGB2.CGB2Proof.mp
    (sw_cSwap (OpenTuring.Calculus.CGB2.cI a b) (OpenTuring.Calculus.CGB2.cI b c)
    (OpenTuring.Calculus.CGB2.cI a c)) (sw_cB a b c)

theorem sw_axA7_any (a d h u : Nat) :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cAxA7 a d h u) :=
    by
  unfold OpenTuring.Calculus.CGB2.cAxA7
  -- cB : ((a -> u) -> d) -> (d -> a) -> ((a -> u) -> a)
  -- cComp (cPeirce a u) (cK a h) : ((a -> u) -> a) -> (h -> a)
  -- Compose inside the second argument via cB' twice!
  have hpeirK :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI a u) a)
    (OpenTuring.Calculus.CGB2.cI h a)) :=
    sw_cComp (sw_cPeirce a u) (sw_cK a h)
  have hstep :
    OpenTuring.Calculus.CGB2.CGB2Proof (OpenTuring.Calculus.CGB2.cI
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI d a)
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI a u) a))
    (OpenTuring.Calculus.CGB2.cI (OpenTuring.Calculus.CGB2.cI d a)
    (OpenTuring.Calculus.CGB2.cI h a))) :=
    OpenTuring.Calculus.CGB2.CGB2Proof.mp
      (sw_cB' (OpenTuring.Calculus.CGB2.cI d a) (OpenTuring.Calculus.CGB2.cI
      (OpenTuring.Calculus.CGB2.cI a u) a) (OpenTuring.Calculus.CGB2.cI h a))
      hpeirK
  exact sw_cComp (sw_cB (OpenTuring.Calculus.CGB2.cI a u) d a) hstep

private theorem lg_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) (cI v3 v0))) :=
  CGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem lg_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI v1 v3)) (cI v4 (cI v1 v3))) :=
  CGB2Proof.mp (lg_luk1 (cI v1 v3) v0 (cI (cI v0 v1) (cI v2 v1)) v4
    (Nat.le_trans (left_le_cI_logic v0 v1) (left_le_cI_logic _ _))) (lg_luk1 v1 v3 v0 v2 h0)

private theorem lg_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI (cI v3 v1) (cI v4 v1)))
      (cI v5 (cI (cI v3 v1) (cI v4 v1)))) :=
  CGB2Proof.mp (lg_luk1 (cI (cI v3 v1) (cI v4 v1)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI_logic v0 (cI v1 v2))) (lg_luk2 v3 v1 v4 v2 v0 h0)

private theorem lg_luk4 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v1) (cI v3 v1))) :=
  CGB2Proof.mp (lg_luk3 (cI v1 0) v1 v2 (cI v1 v2) v3 v0 (right_le_cI_logic v1 v2))
    (lg_luk1 v1 0 (cI v1 v2) v3 (Nat.zero_le _))

private theorem lg_luk5 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v0) (cI v2 v0)) :=
  CGB2Proof.mp (lg_luk4 0 v0 v1 v2) CGB2Proof.ax0

private theorem lg_luk6 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v1 v2)) (cI v3 (cI v1 v2))) :=
  CGB2Proof.mp (lg_luk1 (cI v1 v2) v1 (cI v0 v1) v3 (right_le_cI_logic v0 v1)) (lg_luk5 v1 v2 v0)

private theorem lg_luk7 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 v1)) (cI v4 (cI v3 v1))) :=
  CGB2Proof.mp (lg_luk1 (cI v3 v1) (cI v1 v2) (cI v0 (cI v1 v2)) v4
    (right_le_cI_logic v0 (cI v1 v2))) (lg_luk6 v3 v1 v2 v0)

private theorem lg_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI v2 v4))) (cI v5 (cI v3 (cI v2 v4)))) :=
  CGB2Proof.mp (lg_luk1 (cI v3 (cI v2 v4)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI_logic v0 (cI v1 v2))) (lg_luk7 v3 v2 v4 v1 v0)

private theorem lg_luk9 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v3) (cI v2 v3))) :=
  CGB2Proof.mp (lg_luk8 (cI v3 0) v1 v2 (cI (cI v1 v2) v3) v3 v0)
    (lg_luk1 v3 0 (cI v1 v2) v2 (Nat.zero_le _))

private theorem lg_luk10 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI v1 v2)) :=
  CGB2Proof.mp (lg_luk9 0 v0 v1 v2) CGB2Proof.ax0

private theorem lg_luk11 (v0 v1 v2 : Nat) :
    CGB2Proof (cI v0 (cI (cI v0 v1) (cI v2 v1))) :=
  CGB2Proof.mp (lg_luk10 (cI v1 0) v0 (cI (cI v0 v1) (cI v2 v1)))
    (lg_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem lg_luk12 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) (cI v3 v2)) v0) (cI v4 v0)) :=
  CGB2Proof.mp (lg_luk1 v0 v1 (cI (cI (cI v0 v1) v2) (cI v3 v2)) v4
    (Nat.le_trans (Nat.le_trans (right_le_cI_logic v0 v1) (left_le_cI_logic _ _))
      (left_le_cI_logic _ _)))
    (lg_luk11 (cI v0 v1) v2 v3)

private theorem lg_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 (cI (cI (cI v1 v2) v3)
      (cI v4 v3)))) :=
  CGB2Proof.mp (lg_luk1 (cI (cI (cI v1 v2) v3) (cI v4 v3)) v1 (cI v0 v1) v5
    (right_le_cI_logic v0 v1)) (lg_luk12 v1 v2 v3 v4 v0)

private theorem lg_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 v1)) (cI v6 (cI v5 v1))) :=
  CGB2Proof.mp (lg_luk1 (cI v5 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))
    (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) v6
    (right_le_cI_logic v0 _)) (lg_luk13 v5 v1 v2 v3 v4 v0)

private theorem lg_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))
      (cI v7 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))) :=
  CGB2Proof.mp (lg_luk1 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))) (cI v1 v2)
    (cI v0 (cI v1 v2)) v7 (right_le_cI_logic v0 (cI v1 v2))) (lg_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem lg_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) (cI v3 v4)) (cI (cI (cI v2 v5) v4) (cI v3 v4)))) :=
  CGB2Proof.mp (lg_luk15 (cI (cI v3 v4) 0) v1 v2 (cI (cI v1 v2) (cI v3 v4)) v5 v4 v3 v0)
    (lg_luk1 (cI v3 v4) 0 (cI v1 v2) (cI (cI v2 v5) v4) (Nat.zero_le _))

private theorem lg_luk17 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI (cI v1 v4) v3) (cI v2 v3))) :=
  CGB2Proof.mp (lg_luk16 0 v0 v1 v2 v3 v4) CGB2Proof.ax0

private theorem lg_luk18 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI v0 v3) (cI v2 v3))) :=
  CGB2Proof.mp (lg_luk17 (cI v3 0) v0 (cI v0 v3) (cI v2 v3) v1)
    (lg_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem lg_luk19 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI v0 (cI v1 v2)) (cI (cI (cI v0 v3) v2) (cI v1 v2))) :=
  CGB2Proof.mp (lg_luk18 v0 v3 (cI (cI v0 v3) v2) (cI v1 v2)) (lg_luk11 (cI v0 v3) v2 v1)

private theorem lg_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v3) (cI v4 v0)) (cI (cI v2 v0) (cI v4 v0))) :=
  CGB2Proof.mp (lg_luk19 (cI (cI v0 v1) v2) (cI v2 v0) (cI v4 v0) v3) (lg_luk1 v0 v1 v2 v4 h0)

private theorem lg_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI (cI (cI v1 v3) v0) v4))
      (cI v5 (cI (cI (cI v1 v3) v0) v4))) :=
  CGB2Proof.mp (lg_luk1 (cI (cI (cI v1 v3) v0) v4) (cI v2 v1) (cI (cI v0 v1) (cI v2 v1)) v5
    (right_le_cI_logic (cI v0 v1) (cI v2 v1))) (lg_luk20 v1 v3 v0 v4 v2 h0)

private theorem lg_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ cI v4 v2) (h1 : v5 ≤ v4) :
    CGB2Proof (cI v0 (cI (cI (cI (cI v1 v2) v3) (cI v4 v2)) (cI (cI (cI v2 v5) v4) (cI v1 v2)))) :=
  CGB2Proof.mp (lg_luk21 (cI v4 v2) (cI v1 v2) (cI (cI v2 v5) v4) v3
    (cI (cI (cI v2 v5) v4) (cI v1 v2)) v0 h0)
    (lg_luk21 v4 v2 v1 v5 (cI v1 v2) (cI (cI (cI v1 v2) v3) (cI v4 v2)) h1)

private theorem lg_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤ cI v3 v1) (h1 : v4 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v3) (cI v0 v1))) :=
  CGB2Proof.mp (lg_luk22 0 v0 v1 v2 v3 v4 h0 h1) CGB2Proof.ax0

private theorem lg_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v0) (cI v3 v1))) :=
  CGB2Proof.mp (lg_luk17 (cI (cI v3 v1) 0) (cI v0 v1) (cI (cI v1 v4) v0) (cI v3 v1) v2)
    (lg_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem lg_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) v3) (cI (cI v3 v1) (cI v0 v1))) :=
  CGB2Proof.mp (lg_luk24 v3 (cI v0 v1) (cI v0 v1) (cI v3 v1) v2 h0) (lg_luk18 v3 (cI v0 v1) v0 v1)

private theorem lg_luk26 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI v1 v1)) :=
  CGB2Proof.mp (lg_luk6 (cI v1 0) v1 v1 v0) (lg_luk5 v1 0 v1)

private theorem lg_cId (a : Nat) : CGB2Proof (cI a a) :=
  CGB2Proof.mp (lg_luk26 0 a) CGB2Proof.ax0

private theorem lg_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) v0)) :=
  CGB2Proof.mp (lg_luk24 v2 v0 v0 (cI v2 v0) v1 h0) (lg_cId (cI (cI v2 v0) v0))

private theorem lg_luk29 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI (cI v0 v1) v1)) :=
  CGB2Proof.mp (lg_luk10 (cI v1 0) v0 (cI (cI v0 v1) v1)) (lg_luk28 v1 0 v0 (Nat.zero_le _))

private theorem lg_luk30 (v0 v1 v2 : Nat) : CGB2Proof (cI (cI v0 v1) (cI (cI (cI v0 v2) v1) v1)) :=
  CGB2Proof.mp (lg_luk18 v0 v2 (cI (cI v0 v2) v1) v1) (lg_luk29 (cI v0 v2) v1)

private theorem lg_luk31 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI (cI (cI v0 v3) v1) v1)) (cI (cI (cI v0 v3) v1) v1)) :=
  CGB2Proof.mp (lg_luk30 (cI v0 v1) (cI (cI (cI v0 v3) v1) v1) v2) (lg_luk30 v0 v1 v3)

private theorem lg_luk32 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v2) v3) (cI (cI v0 v2) v3)) :=
  CGB2Proof.mp (lg_luk25 (cI v0 v2) v3 (cI (cI (cI v0 v1) v2) v2)
    (cI (cI (cI v0 v1) v2) v2) (Nat.le_refl _)) (lg_luk31 v0 v2 v3 v1)

private theorem lg_cB (a b c : Nat) : CGB2Proof (cI (cI a b) (cI (cI b c) (cI a c))) :=
  CGB2Proof.mp (lg_luk32 a c b (cI (cI b c) (cI a c))) (lg_luk25 a c b b (Nat.le_refl _))

private theorem lg_cPeirce (a b : Nat) : CGB2Proof (cI (cI (cI a b) a) a) :=
  CGB2Proof.mp (lg_luk30 a a b) (lg_cId a)

private theorem lg_cK (a b : Nat) : CGB2Proof (cI a (cI b a)) :=
  CGB2Proof.mp (lg_luk10 (cI 0 b) a (cI b a)) (lg_luk10 0 b a)

private theorem lg_cComp {a b c : Nat} (hab : CGB2Proof (cI a b)) (hbc : CGB2Proof (cI b c)) :
    CGB2Proof (cI a c) :=
  CGB2Proof.mp (CGB2Proof.mp (lg_cB a b c) hab) hbc

private theorem lg_cSwap (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI b (cI a c))) :=
  lg_cComp (lg_cB a (cI b c) c) (CGB2Proof.mp (lg_cB b (cI (cI b c) c) (cI a c)) (lg_luk29 b c))

private theorem lg_cB' (a b c : Nat) : CGB2Proof (cI (cI b c) (cI (cI a b) (cI a c))) :=
  CGB2Proof.mp (lg_cSwap (cI a b) (cI b c) (cI a c)) (lg_cB a b c)

theorem logic_axA7_any (a d h u : Nat) : CGB2Proof (cAxA7 a d h u) := by
  unfold cAxA7
  -- cB : ((a -> u) -> d) -> (d -> a) -> ((a -> u) -> a)
  -- cComp (cPeirce a u) (cK a h) : ((a -> u) -> a) -> (h -> a)
  -- Compose inside the second argument via cB' twice!
  have hpeirK : CGB2Proof (cI (cI (cI a u) a) (cI h a)) :=
    lg_cComp (lg_cPeirce a u) (lg_cK a h)
  have hstep : CGB2Proof (cI (cI (cI d a) (cI (cI a u) a)) (cI (cI d a) (cI h a))) :=
    CGB2Proof.mp (lg_cB' (cI d a) (cI (cI a u) a) (cI h a)) hpeirK
  exact lg_cComp (lg_cB (cI a u) d a) hstep

/-! ## 2. Self-Inverse Constructive Involution `sw : Nat → Nat` (`MUL4P4` `+4`-shifted) -/

def sw (n : Nat) : Nat :=
  if h : n < 4 then n
  else 4 * Cantor.pair (sw (Cantor.unpairRight ((n - 4) / 4))) (sw (Cantor.unpairLeft ((n - 4) / 4))) + 4 + (n - 4) % 4
termination_by n
decreasing_by
  · have hle : Cantor.unpairRight ((n - 4) / 4) ≤ (n - 4) / 4 := Cantor.unpair_right_le _
    omega
  · have hle : Cantor.unpairLeft ((n - 4) / 4) ≤ (n - 4) / 4 := Cantor.unpair_left_le _
    omega

theorem sw_lt4 {n : Nat} (h : n < 4) : sw n = n := by
  rw [sw, dite_eq_left h]

theorem sw_zero : sw 0 = 0 := sw_lt4 (by decide)
theorem sw_one : sw 1 = 1 := sw_lt4 (by decide)
theorem sw_two : sw 2 = 2 := sw_lt4 (by decide)

theorem sw_invol (n : Nat) : sw (sw n) = n := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [sw_lt4 h, sw_lt4 h]
  · have hge : ¬ (n < 4) := by omega
    have hsw : sw n = 4 * Cantor.pair (sw (Cantor.unpairRight ((n - 4) / 4))) (sw (Cantor.unpairLeft ((n - 4) / 4))) + 4 +
      (n - 4) % 4 := by
      rw [sw, dite_eq_right hge]
    rw [hsw]
    let q := (n - 4) / 4
    let r := (n - 4) % 4
    have hr_lt : r < 4 := Nat.mod_lt (n - 4) (by decide)
    have hge4 : ¬ (4 * Cantor.pair (sw (Cantor.unpairRight q)) (sw (Cantor.unpairLeft q)) + 4 + r < 4) := by omega
    rw [sw, dite_eq_right hge4]
    have hdiv : (4 * Cantor.pair (sw (Cantor.unpairRight q)) (sw (Cantor.unpairLeft q)) + 4 + r - 4) / 4 =
        OpenTuring.Encoding.Pairing.Cantor.pair (sw (Cantor.unpairRight q)) (sw (Cantor.unpairLeft q)) := by
      omega
    have hmod : (4 * Cantor.pair (sw (Cantor.unpairRight q)) (sw (Cantor.unpairLeft q)) + 4 + r - 4) % 4 = r := by omega
    rw [hdiv, hmod, Cantor.unpairRight_pair, Cantor.unpairLeft_pair]
    have hlt1 : Cantor.unpairLeft q < n := by
      have bound : Cantor.unpairLeft q ≤ q := Cantor.unpair_left_le q
      omega
    have hlt2 : Cantor.unpairRight q < n := by
      have bound : Cantor.unpairRight q ≤ q := Cantor.unpair_right_le q
      omega
    rw [sw_invol (Cantor.unpairLeft q), sw_invol (Cantor.unpairRight q)]
    simp only [Cantor.unpairLeft, Cantor.unpairRight, Cantor.pair_unpair]
    omega
termination_by n

theorem sw_inj {a b : Nat} (h : sw a = sw b) : a = b := by
  have h1 := congrArg sw h
  rwa [sw_invol, sw_invol] at h1

private theorem sw_tag (x y t : Nat) (ht : t < 4) :
    sw (4 * Cantor.pair x y + 4 + t) = 4 * Cantor.pair (sw y) (sw x) + 4 + t := by
  have hge4 : ¬ (4 * Cantor.pair x y + 4 + t < 4) := by omega
  rw [sw, dite_eq_right hge4]
  have hdiv : (4 * Cantor.pair x y + 4 + t - 4) / 4 = OpenTuring.Encoding.Pairing.Cantor.pair x y := by
    omega
  have hmod : (4 * Cantor.pair x y + 4 + t - 4) % 4 = t := by omega
  rw [hdiv, hmod, Cantor.unpairRight_pair, Cantor.unpairLeft_pair]

theorem sw_cI_sw (a b : Nat) : sw (OpenTuring.Calculus.CGB2.cI a b) = cI (sw a) (sw b) :=
  by
  simpa [OpenTuring.Calculus.CGB2.cI, cI] using sw_tag b a 0 (by decide)

theorem sw_cQ_sw (x a : Nat) : sw (OpenTuring.Calculus.CGB2.cQ x a) = cQ (sw x) (sw a) :=
  by
  simpa [OpenTuring.Calculus.CGB2.cQ, cQ,
    Nat.add_assoc] using sw_tag x a 1 (by decide)

theorem sw_cM_sw (a b : Nat) : sw (OpenTuring.Calculus.CGB2.cM a b) = cM (sw a) (sw b) :=
  by
  simpa [OpenTuring.Calculus.CGB2.cM, cM,
    Nat.add_assoc] using sw_tag b a 2 (by decide)

theorem sw_cE_sw (a b : Nat) : sw (OpenTuring.Calculus.CGB2.cE a b) = cE (sw a) (sw b) :=
  by
  simpa [OpenTuring.Calculus.CGB2.cE, cE,
    Nat.add_assoc] using sw_tag b a 3 (by decide)

theorem sw_cI (a b : Nat) : sw (cI a b) = OpenTuring.Calculus.CGB2.cI (sw a) (sw b) := by
  simpa [cI, OpenTuring.Calculus.CGB2.cI] using sw_tag a b 0 (by decide)

theorem sw_cQ (x a : Nat) : sw (cQ x a) = OpenTuring.Calculus.CGB2.cQ (sw x) (sw a) := by
  simpa [cQ, OpenTuring.Calculus.CGB2.cQ,
    Nat.add_assoc] using sw_tag a x 1 (by decide)

theorem sw_cM (a b : Nat) : sw (cM a b) = OpenTuring.Calculus.CGB2.cM (sw a) (sw b) := by
  simpa [cM, OpenTuring.Calculus.CGB2.cM,
    Nat.add_assoc] using sw_tag a b 2 (by decide)

theorem sw_cE (a b : Nat) : sw (cE a b) = OpenTuring.Calculus.CGB2.cE (sw a) (sw b) := by
  simpa [cE, OpenTuring.Calculus.CGB2.cE,
    Nat.add_assoc] using sw_tag a b 3 (by decide)

theorem logic_of_sw {n : Nat} (hp : OpenTuring.Calculus.CGB2.CGB2Proof n) :
    CGB2Proof (sw n) := by
  induction hp with
  | ax0 => rw [sw_zero]; exact .ax0
  | axA16 a d h =>
    simp only [OpenTuring.Calculus.CGB2.cAxA16, sw_cI_sw, sw_cQ_sw, sw_two]
    exact .axA16 (sw a) (sw d) (sw h)
  | axA5' a d h =>
    simp only [OpenTuring.Calculus.CGB2.cAxA5', sw_cI_sw, sw_cQ_sw]
    exact .axA5' (sw a) (sw d) (sw h)
  | axA2 d h =>
    simp only [OpenTuring.Calculus.CGB2.cAxA2, sw_cI_sw, sw_cQ_sw, sw_cE_sw, sw_two]
    exact .axA2 (sw d) (sw h)
  | axA7 a d h u _ =>
    simp only [OpenTuring.Calculus.CGB2.cAxA7, sw_cI_sw]
    exact logic_axA7_any (sw a) (sw d) (sw h) (sw u)
  | axG a d h had hah =>
    simp only [OpenTuring.Calculus.CGB2.cAxG, OpenTuring.Calculus.CGB2.cVMQ,
      OpenTuring.Calculus.CGB2.cA34Q, OpenTuring.Calculus.CGB2.cCoreQ,
      OpenTuring.Calculus.CGB2.cHP, OpenTuring.Calculus.CGB2.cHS,
      OpenTuring.Calculus.CGB2.cSubQ, OpenTuring.Calculus.CGB2.cHB,
      sw_cI_sw, sw_cQ_sw, sw_cM_sw, sw_cE_sw, sw_two]
    exact .axG (sw a) (sw d) (sw h) (fun heq => had (sw_inj heq)) (fun heq => hah (sw_inj heq))
  | mp _ _ ih₁ ih₂ =>
    rw [sw_cI_sw] at ih₁
    exact .mp ih₁ ih₂
  | gen d _ ih =>
    rw [sw_cQ_sw]
    exact .gen (sw d) ih

theorem sw_of_logic {n : Nat} (hp : CGB2Proof n) :
    OpenTuring.Calculus.CGB2.CGB2Proof (sw n) := by
  induction hp with
  | ax0 => rw [sw_zero]; exact .ax0
  | axA16 a d h =>
    simp only [cAxA16, sw_cI, sw_cQ, sw_two]
    exact .axA16 (sw a) (sw d) (sw h)
  | axA5' a d h =>
    simp only [cAxA5', sw_cI, sw_cQ]
    exact .axA5' (sw a) (sw d) (sw h)
  | axA2 d h =>
    simp only [cAxA2, sw_cI, sw_cQ, sw_cE, sw_two]
    exact .axA2 (sw d) (sw h)
  | axA7 a d h u _ =>
    simp only [cAxA7, sw_cI]
    exact sw_axA7_any (sw a) (sw d) (sw h) (sw u)
  | axG a d h had hah =>
    simp only [cAxG, cVMQ, cA34Q, cCoreQ, cHP, cHS, cSubQ, cHB,
      sw_cI, sw_cQ, sw_cM, sw_cE, sw_two]
    exact .axG (sw a) (sw d) (sw h) (fun heq => had (sw_inj heq)) (fun heq => hah (sw_inj heq))
  | mp _ _ ih₁ ih₂ =>
    rw [sw_cI] at ih₁
    exact .mp ih₁ ih₂
  | gen d _ ih =>
    rw [sw_cQ]
    exact .gen (sw d) ih

theorem cGB2Inconsistent_iff :
    OpenTuring.Calculus.CGB2.CGB2Inconsistent ↔ Named.CGB2Inconsistent :=
  ⟨fun h => by have h1 := logic_of_sw h; rwa [sw_one] at h1,
   fun h => by have h1 := sw_of_logic h; rwa [sw_one] at h1⟩

end OpenTuring.ClassicalProof.CGB2Iso
