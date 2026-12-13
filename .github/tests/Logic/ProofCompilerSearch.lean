module
import OpenTuring.Logic.ProofTransfer.Search
meta import OpenTuring.Logic.ProofTransfer.Search

set_option warningAsError true in
assert_not_imported OpenTuring.Arithmetic.Presentation.Effective
  Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language

open OpenTuring.Logic.ProofTransfer

namespace ProofCompilerSearchConsumer

def source (d p : Nat) : Prop := d = p + 1

def target (e q : Nat) : Prop := e = q + 2

def decode (d : Nat) : Option Nat := Nat.casesOn d none some

def check (e q : Nat) : Bool := decide (e = q + 2)

theorem decode_computable : Computable decode :=
  (Primrec.nat_casesOn₁ none Primrec.option_some).to_comp

theorem check_computable : Computable₂ check :=
  (Primrec.eq.decide.comp Primrec.fst
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))).to_comp

theorem decode_correct (d p : Nat) : decode d = some p ↔ source d p := by
  cases d <;> simp [decode, source]

theorem check_correct (e q : Nat) : check e q = true ↔ target e q := by
  simp [check, target]

theorem preserves : DerivationPreservation Nat.succ
    (fun p => ∃ d, source d p) (fun q => ∃ e, target e q) :=
  fun p _ => ⟨p.succ + 2, rfl⟩

def compiler : ProofCompiler source target :=
  ProofCompiler.bySearch decode check Nat.succ decode_computable check_computable
    Computable.succ decode_correct check_correct preserves

-- These evaluate the actual decoder, translation, and unbounded search.
#guard compiler.proof 0 == 0
#guard compiler.proof 1 == 3
#guard compiler.proof 4 == 6

example (d p : Nat) (valid : source d p) : target (compiler.proof d) p.succ :=
  compiler.correct d p valid

example : compiler.proof 0 = 0 :=
  ProofCompiler.bySearch_invalid decode_computable check_computable Computable.succ
    decode_correct check_correct preserves rfl

-- An input code with no source conclusion does not acquire a target proof.
example : ¬target (compiler.proof 0) 1 := by
  rw [show compiler.proof 0 = 0 from
    ProofCompiler.bySearch_invalid decode_computable check_computable Computable.succ
      decode_correct check_correct preserves rfl]
  simp [target]

-- Search termination cannot be manufactured for an unprovable translation.
example : ¬DerivationPreservation Nat.succ
    (fun p => ∃ d, source d p) (fun _ => False) := by
  intro impossible
  exact impossible 0 ⟨1, rfl⟩

end ProofCompilerSearchConsumer
