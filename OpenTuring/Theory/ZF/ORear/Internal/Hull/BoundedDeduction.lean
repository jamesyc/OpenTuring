/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.PredicateDeduction

/-! Bounded axiom relabeling in the schematic deduction tree. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.Calculus.ORear

namespace NDP

def noPure {Ax : FOFormulaP → Prop} : ∀ {Γ φ}, NDP Ax Γ φ → Bool
  | _, _, .ax _ => true
  | _, _, .hyp _ => true
  | _, _, .weaken _ d => d.noPure
  | _, _, .impI d => d.noPure
  | _, _, .impE d1 d2 => d1.noPure && d2.noPure
  | _, _, .efq _ d => d.noPure
  | _, _, .dne d => d.noPure
  | _, _, .allI _ d => d.noPure
  | _, _, .allE _ _ d => d.noPure
  | _, _, .allDist d => d.noPure
  | _, _, .eqRefl _ => true
  | _, _, .eqTrans _ _ _ => true
  | _, _, .eqMemL _ _ _ => true
  | _, _, .eqMemR _ _ _ => true
  | _, _, .eqPred _ _ _ _ _ => true
  | _, _, .ofPure _ _ => false

/-- Relabel the axiom leaves of a bounded derivation, retaining its proof
shape and exact variable bound. Ordinary axiom leaves carry their own
bound. An opaque pure proof has no inspectable leaves: callers must either
exclude this case or provide a map for its whole axiom witness. -/
def mapAxiomsAtBound {Ax Ax' : FOFormulaP → Prop} {B : Nat}
    (mapLeaf : ∀ {φ}, Ax φ → φ.freshVar ≤ B → Ax' φ) :
    ∀ {Γ φ} (d : NDP Ax Γ φ), d.varBound ≤ B →
      (d.noPure = false → (∀ ψ, ZFAx ψ → Ax (toFormulaP ψ)) →
        (∀ ψ, ZFAx ψ → Ax' (toFormulaP ψ))) →
      { d' : NDP Ax' Γ φ // d'.varBound = d.varBound }
  | _, _, .ax h, hb, _ => ⟨.ax (mapLeaf h (Nat.le_trans (Nat.le_max_left _ _) hb)), rfl⟩
  | _, _, .hyp h, _, _ => ⟨.hyp h, rfl⟩
  | _, _, .weaken ψ d, hb, hp => by
    let p := mapAxiomsAtBound mapLeaf d (Nat.le_trans (Nat.le_max_right _ _) hb) hp
    exact ⟨.weaken ψ p.val, by simp only [varBound, p.property]⟩
  | _, _, .impI d, hb, hp =>
    let p := mapAxiomsAtBound mapLeaf d hb hp
    ⟨.impI p.val, p.property⟩
  | _, _, .impE d₁ d₂, hb, hp => by
    let p₁ := mapAxiomsAtBound mapLeaf d₁ (Nat.le_trans (Nat.le_max_left _ _) hb)
      (fun h => hp (by simp [noPure, h]))
    let p₂ := mapAxiomsAtBound mapLeaf d₂ (Nat.le_trans (Nat.le_max_right _ _) hb)
      (fun h => hp (by simp [noPure, h]))
    exact ⟨.impE p₁.val p₂.val, by simp only [varBound, p₁.property, p₂.property]⟩
  | _, _, .efq φ d, hb, hp =>
    let p := mapAxiomsAtBound mapLeaf d (Nat.le_trans (Nat.le_max_right _ _) hb) hp
    ⟨.efq φ p.val, by simp only [varBound, p.property]⟩
  | _, _, .dne d, hb, hp =>
    let p := mapAxiomsAtBound mapLeaf d hb hp
    ⟨.dne p.val, p.property⟩
  | _, _, .allI hfr d, hb, hp =>
    let p := mapAxiomsAtBound mapLeaf d (Nat.le_trans (Nat.le_max_right _ _) hb) hp
    ⟨.allI hfr p.val, by simp only [varBound, p.property]⟩
  | _, _, .allE hbx hby d, hb, hp =>
    let p := mapAxiomsAtBound mapLeaf d
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hb)) hp
    ⟨.allE hbx hby p.val, by simp only [varBound, p.property]⟩
  | _, _, .allDist d, hb, hp =>
    let p := mapAxiomsAtBound mapLeaf d (Nat.le_trans (Nat.le_max_right _ _) hb) hp
    ⟨.allDist p.val, by simp only [varBound, p.property]⟩
  | _, _, .eqRefl x, _, _ => ⟨.eqRefl x, rfl⟩
  | _, _, .eqTrans x y z, _, _ => ⟨.eqTrans x y z, rfl⟩
  | _, _, .eqMemL x y z, _, _ => ⟨.eqMemL x y z, rfl⟩
  | _, _, .eqMemR x y z, _, _ => ⟨.eqMemR x y z, rfl⟩
  | _, _, .eqPred xs idx y hidx hok, _, _ => ⟨.eqPred xs idx y hidx hok, rfl⟩
  | _, _, .ofPure hpure d₀, _, hp => ⟨.ofPure (hp rfl hpure) d₀, rfl⟩

end NDP
end OpenTuring.Theory.ZF.ORear.Internal.Hull
