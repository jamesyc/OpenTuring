module
public import OpenTuring.SetTheory.Supported.Tokens
public import OpenTuring.SetTheory.Supported.PathSyntax

/-! Fixed first-order syntax for represented path tokens and token sets. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

def tokenAtDef : SetTheorySemisentence 3 :=
  “pool level token. ∃ vertex ∈ pool, ∃ path ∈ pool,
    !kpair.dfn token vertex path ∧ !pathAtDef path level ∧
    (!Pool.isAtomDef vertex ∨ !Pool.isLabelDef vertex) ∧
    (!Pool.zeroDef level → !Pool.isAtomDef vertex)”

def tokensDef : SetTheorySemisentence 3 :=
  “out pool level. ∀ token, token ∈ out ↔ !tokenAtDef pool level token”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem tokenAtDef_defines : Defined (fun v : Fin 3 → V => TokenAt (v 0) (v 1) (v 2)) tokenAtDef :=
  .mk fun v => by
    simp [tokenAtDef, kpair.defined.iff, pathAtDef_defines.iff, Pool.isAtom_defines.iff,
      Pool.isLabel_defines.iff, Pool.zeroDef_defines.iff, tokenAt_iff_exists]

theorem tokensDef_defines : Defined (fun v : Fin 3 → V => v 0 = tokens (v 1) (v 2)) tokensDef := by
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [tokensDef, tokenAtDef_defines.iff, mem_tokens, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

end OpenTuring.SetTheory.Supported
