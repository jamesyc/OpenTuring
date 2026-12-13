module
import OpenTuring.Search.Arithmetic.LexicalPlacement

set_option warningAsError true in
assert_not_imported I3_276.Search.Compile

open OpenTuring.Compiler OpenTuring.Compiler.Lexical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

private def rows : Rows Nat := fun _ => some .halt

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {R : Nat → M → Prop} {H : Prop}
    (vm : CodeMachine (Fin.val (n := 13)) rows R H) {s : M} (seen : R 0 s) : H := by
  have placed : Placed (Fin.val (n := 13)) rows (.op .halt) 0 (fun _ => 0) := .halt rfl
  have stopped : (Program.op (Reg := Fin 13) .halt).Runs .halt s s := ⟨rfl, rfl⟩
  simpa [End] using placed_sound vm placed stopped seen
