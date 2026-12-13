module
import OpenTuring.Arithmetic.Interpretation.CodedValidity
import OpenTuring.FirstOrder.MembershipLanguage

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Interpretation OpenTuring.Arithmetic.Interpretation.CodedRelational

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A compiler of set-language atoms that outputs target truth exactly on arity two. -/
noncomputable def compileAtom (_q k _r _args : V) : V := if k = 2 then ^⊤ else ^⊥

noncomputable def compileAtomDef : 𝚺ᴬ₁.Semisentence 5 :=
  .mkSigma “y q k r v. (k = 2 → !qqVerumDef y) ∧ (k ≠ 2 → !qqFalsumDef y)”

theorem compileAtom_defined : 𝚺ᴬ₁-Function₄ (compileAtom : V → V → V → V → V) via compileAtomDef :=
  .mk fun w => by
    by_cases h : w 2 = 2 <;> simp [compileAtomDef, compileAtom, h]

example (domain : Semisentence ℒₛₑₜ 2) (e n k r args : V)
    (hr : (ℒₛₑₜ).IsRel k r) (hargs : IsUTermVec ℒₛₑₜ k args) :
    translate ℒₛₑₜ (formulaConstruction domain compileAtom compileAtomDef compileAtom_defined)
      e n (^rel k r args) = (if k = 2 then ^⊤ else ^⊥) := by
  unfold translate
  rw [(formulaConstruction domain compileAtom compileAtomDef compileAtom_defined).result_rel
    (L := ℒₛₑₜ) hr hargs]
  rfl

example (domain : Semisentence ℒₛₑₜ 2) (e : V) :
    translate ℒₛₑₜ (formulaConstruction domain compileAtom compileAtomDef compileAtom_defined)
      e 0 (^rel 2 1 (^&0 ∷ ^&1 ∷ (0 : V))) = ^⊤ := by
  unfold translate
  rw [(formulaConstruction domain compileAtom compileAtomDef compileAtom_defined).result_rel
    (L := ℒₛₑₜ) (by simp : (ℒₛₑₜ).IsRel (2 : V) 1)
    (by simp : IsUTermVec ℒₛₑₜ (2 : V) (^&0 ∷ ^&1 ∷ (0 : V)))]
  simp [formulaConstruction, compileAtom]

noncomputable example (domain : Semisentence ℒₛₑₜ 2) {n : ℕ}
    (marker : Bootstrapping.Semiterm V ℒₛₑₜ n)
    (p : Bootstrapping.Semiformula V ℒₛₑₜ n) :
    Bootstrapping.Semiformula V ℒₛₑₜ n :=
  translateFormula domain compileAtom compileAtomDef compileAtom_defined
    (fun {_ _ k r _} _ hr _ => by
      have hk := ((OpenTuring.FirstOrder.MembershipLanguage.set_isRel k r).mp hr).1
      simp [compileAtom, hk])
    marker p
