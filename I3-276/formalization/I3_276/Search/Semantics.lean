module
public import I3_276.Search.Program
public import OpenTuring.Compiler.Program
open OpenTuring (Store)

@[expose] public section

open OpenTuring

namespace I3_276.Search


inductive Flow where
  | normal | go (label : Label) | halt
  deriving DecidableEq, Repr

/-- The concrete program uses registers 0 through 10. The reference (Store Nat (Fin 12))
also has a twelfth unused slot. -/
def reg (r : Nat) : (Fin 12) := ⟨r % 12, Nat.mod_lt _ (by decide)⟩

def debit (s : (Store Nat (Fin 12))) (r : Nat) : (Store Nat (Fin 12)) := s.set (reg r) (s (reg r) - 1)

/-- Big-step semantics for the actual source AST. (Program (Fin 12))-counter transfers
and halting exit through any enclosing sequence or loop. -/
inductive Runs : Stmt → (Store Nat (Fin 12)) → Flow → (Store Nat (Fin 12)) → Prop where
  | inc (s : (Store Nat (Fin 12))) (r : Nat) : Runs (.inc r) s .normal (s.set (reg r) (s (reg r) + 1))
  | nil (s : (Store Nat (Fin 12))) : Runs (.seq []) s .normal s
  | cons : Runs p s .normal t → Runs (.seq ps) t out lastStore → Runs (.seq (p::ps)) s out lastStore
  | consExit : out ≠ .normal → Runs p s out t → Runs (.seq (p::ps)) s out t
  | pos : s (reg r) ≠ 0 → Runs p (debit s r) out t → Runs (.branch r p q) s out t
  | zero : s (reg r) = 0 → Runs q s out t → Runs (.branch r p q) s out t
  | loopZero (body : Stmt) : s (reg r) = 0 → Runs (.loop r false body) s .normal s
  | loopPos : s (reg r) ≠ 0 → Runs body (debit s r) .normal t →
      Runs (.loop r false body) t out lastStore → Runs (.loop r false body) s out lastStore
  | loopExit : s (reg r) ≠ 0 → out ≠ .normal → Runs body (debit s r) out t →
      Runs (.loop r false body) s out t
  | post : Runs body s .normal t → Runs (.loop r false body) t out lastStore →
      Runs (.loop r true body) s out lastStore
  | postExit : out ≠ .normal → Runs body s out t → Runs (.loop r true body) s out t
  | go (l : Label) (s : (Store Nat (Fin 12))) : Runs (.go l) s (.go l) s
  | halt (s : (Store Nat (Fin 12))) : Runs .halt s .halt s

end I3_276.Search
