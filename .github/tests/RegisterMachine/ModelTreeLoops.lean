module
import OpenTuring.RegisterMachine.ModelTree.Cantor

set_option warningAsError true
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.CertificateVerification
  OpenTuring.Calculus.CGB2.Registers.Nine

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.ModelTree

namespace TreeLoopConsumer

private def copy : ProgramTree 4 :=
  .node 3 (.leaf (.dec 2)) (.node 2 (.leaf (.inc 3)) (.leaf (.incContinue 0 2)))

private def tree : ProgramTree 4 := .node 4 copy (.leaf .halt)

-- Use an actual occurrence and exit; neither the fuel nor either accumulator
-- is restricted to numerals, and the fourth register is outside the footprint.
example {A : Type} [L_arith.Structure A] (pa : A ⊨ PA) (s : Fin 4 → A) :
    ∃ n a b, ArithRMReaches A (tree.programWithFallback id (fun _ => .halt))
      n a b ⟨⟨0, by decide⟩, s⟩
      ⟨⟨3, by decide⟩, Store.set (Store.set (Store.set s 2 (zeroA A))
        3 (addA A (s 3) (s 2))) 0 (addA A (s 0) (s 2))⟩ := by
  have run := Loops.copyTwo (root := tree) (fallback := fun _ => .halt)
    pa (by decide) (by decide) 2 3 0 (by decide) (by decide) (by decide) s
  exact run [false] ⟨0, by decide⟩ rfl rfl ⟨3, by decide⟩ (by decide)

-- The forward edge can be traversed backwards without assuming standardness.
example {A : Type} [L_arith.Structure A] (pa : A ⊨ PA) (q : A) :
    pairC A (fstC A (succA A q)) (sndC A (succA A q)) =
      succA A (pairC A (fstC A q) (sndC A q)) :=
  Loops.cantorEdge pa (fun x y u v => pairC A u v = succA A (pairC A x y))
    (pa_pairC_wrap pa) (pa_pairC_next pa) q

end TreeLoopConsumer
