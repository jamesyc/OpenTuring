module
public import OpenTuring.Calculus.SevenHead.Internal.Tait.Sequent
@[expose] public section

namespace OpenTuring.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.SevenHead.Generic OpenTuring.Calculus.SevenHead.Generic.Logic

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem chiS_conjunction {m p q : V} (hp : IsUFormula ℒₛₑₜ p) (hq : IsUFormula ℒₛₑₜ q) :
    chiS m (p ^⋏ q) = cand (chiS m p) (chiS m q) := by
  simp [chiS,tr_and hp hq,posPair]

theorem chiS_truth (m : V) : chiS m (^⊤ : V) = cneg 1 := by
  simp [chiS,tr_verum,posPair]

namespace IntLogic
variable {Presentation : Type} [ProvabilityPresentation V Presentation] (L : IntLogic V Presentation)

theorem conjunction {a b : V} (ha : L.Pr a) (hb : L.Pr b) : L.Pr (cand a b) := by
  apply (L.pr_iff _).mpr
  simpa using (Ctx.andIntro (S := L.S.toLogic) (Γ := [])
    (.thm ((L.pr_iff a).mp ha)) (.thm ((L.pr_iff b).mp hb))).empty

theorem verums : ∀ n : V, L.Pr (chiS 0 (qqVerums n)) := by
  have top : L.Pr (cneg 1) := (L.pr_iff _).mpr (by
    simpa [cneg] using L.S.toLogic.identity 1)
  apply OpenTuring.ArithmeticModel.induction
  · definability
  · simpa only [qqVerums_zero,chiS_truth] using top
  · intro n ih
    rw [qqVerums_succ,chiS_conjunction (by simp)
      (IsSemiformula.qqVerums (n := 0) n).isUFormula,chiS_truth]
    exact L.conjunction top ih

end IntLogic
end OpenTuring.Internal.Tait
