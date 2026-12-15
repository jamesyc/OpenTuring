module
public import OpenTuring.SetTheory.Supported.Paths
public import OpenTuring.SetTheory.Supported.PoolSyntax

/-! Fixed source formulas for internally finite paths and their types. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def finiteDef : SetTheorySemisentence 1 :=
  “A. ∃ omega, !isω omega ∧ ∃ n ∈ omega, !CardLE.dfn A n”

def pathDef : SetTheorySemisentence 1 :=
  “p. !finiteDef p ∧ ∀ a ∈ p, !IsOrdinal.dfn a ∧ ¬!Pool.zeroDef a”

def pathAtDef : SetTheorySemisentence 2 := “p a. !pathDef p ∧ !sUnion.dfn a p”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem finiteDef_defines : Defined (fun v : Fin 1 → V => InternallyFinite (v 0)) finiteDef :=
  .mk fun v => by simp [finiteDef, ω.defined.iff, CardLE.defined.iff, InternallyFinite]

theorem pathDef_defines : Defined (fun v : Fin 1 → V => Path (v 0)) pathDef :=
  .mk fun v => by simp [pathDef, finiteDef_defines.iff, IsOrdinal.defined.iff, Pool.zeroDef_defines.iff, Path]

theorem pathAtDef_defines : Defined (fun v : Fin 2 → V => PathAt (v 0) (v 1)) pathAtDef :=
  .mk fun v => by simp [pathAtDef, pathDef_defines.iff, sUnion.defined.iff, PathAt, pathType, eq_comm]

end OpenTuring.SetTheory.Supported
