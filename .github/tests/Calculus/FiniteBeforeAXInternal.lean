module
import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Compiler

open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2 OpenTuring.Calculus.CGB2.BeforeAX OpenTuring.Calculus.CGB2.BeforeAX.Internal

noncomputable example {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :
    Internal.Reset (⟨[zeroA A, zeroA A]⟩ : AxiomPrefix A) :=
  Internal.Reset.ofSuffix hPA [] (zeroA A) (zeroA A) rfl (zero_ne_imp hPA _ _)

example {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) (a b c d e : A) :
    Internal.Compiles (⟨[a, b, c, d, e]⟩ : AxiomPrefix A) e :=
  Internal.compiles_axiom hPA (by simp)

example {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
    {t x w d h tail : A} {finish : Option (Memory A)}
    (rest : TailOutcome (⟨[]⟩ : AxiomPrefix A) tail ⟨t, w, zeroA A, x⟩ finish) :
    TailOutcome (⟨[]⟩ : AxiomPrefix A) (Internal.popWord ⟨[]⟩ tail)
      ⟨t, pairC A x w, d, h⟩ finish :=
  popWord_runs hPA rest

-- Internal compiler interfaces accept higher-universe carriers and arbitrary finite argument tuples.
universe u
example {A : Type u} [L_arith.Structure A] (hPA : A ⊨ PA)
    {n : Nat} (E : AxiomPrefix A) {tail start finish : (Fin n → A) → A}
    (ht : OpenTuring.FirstOrder.FiniteDefinableFunction L_arith A tail)
    (hs : OpenTuring.FirstOrder.FiniteDefinableFunction L_arith A start)
    (hf : OpenTuring.FirstOrder.FiniteDefinableFunction L_arith A finish) :
    OpenTuring.FirstOrder.FiniteDefinable L_arith A (fun args =>
      TailExecSome E (tail args) (decodeMemory A (start args)) (decodeMemory A (finish args))) :=
  tailExecSome_defined hPA E ht hs hf
