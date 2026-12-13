module

public import OpenTuring.Compiler.LexicalPlacement
public import OpenTuring.Search.Arithmetic.ProgramEquivalence

@[expose] public section

namespace OpenTuring.Compiler.Lexical

variable {count : Nat} {Target : Type}

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

structure CodeMachine (allocate : Fin count → Target) (rows : Rows Target) (R : Nat → M → Prop) (H : Prop) : Prop where
  definable : ∀ i, 𝚺ᴬ₁-Predicate (R i)
  inc {i j} (r : (Fin count)) (w : M) : rows i = some (.inc (allocate r) j) → R i w →
    R j (Store.writeCode r w (Store.ofCode w r+1))
  decZero {i j z} (r : (Fin count)) (w : M) : rows i = some (.decNZ (allocate r) z j) →
    Store.ofCode w r = 0 → R i w → R z w
  decPos {i j z} (r : (Fin count)) (w : M) : rows i = some (.decNZ (allocate r) z j) →
    Store.ofCode w r ≠ 0 → R i w → R j (Store.writeCode r w (Store.ofCode w r-1))
  stop {i} (w : M) : rows i = some .halt → R i w → H

def End (R : Nat → M → Prop) (H : Prop) (k : Cont) (out : Flow) (w : M) : Prop :=
  if out = .halt then H else R (k out) w

theorem placed_sound {allocate : Fin count → Target} {rows : Rows Target} {R : Nat → M → Prop} {H : Prop}
    (vm : CodeMachine allocate rows R H) {p i k} (placed : Placed allocate rows p i k)
    {s t : M} {out} (run : p.Runs out s t) (seen : R i s) : End R H k out t := by
  induction placed generalizing s t out with
  | inc row =>
    obtain ⟨rfl,rfl⟩ := run
    exact vm.inc _ _ row seen
  | dec row =>
    rcases run with ⟨rfl,z,rfl⟩ | ⟨rfl,nz,rfl⟩
    · exact vm.decZero _ _ row z seen
    · exact vm.decPos _ _ row nz seen
  | @escape i k n eq =>
    obtain ⟨rfl,rfl⟩ := run
    cases n <;> simpa [End,Op.effect] using eq ▸ seen
  | repeatAt eq =>
    obtain ⟨rfl,rfl⟩ := run
    rw [eq] at seen
    exact seen
  | halt row =>
    obtain ⟨rfl,rfl⟩ := run
    exact vm.stop _ row seen
  | @seq p i k j q hp hq ih₁ ih₂ =>
    obtain ⟨n,v,chain,last⟩ := run
    have carry := chain.last_holds (R i) (vm.definable i) seen (fun a b h ⟨mid,one,two⟩ =>
      ih₂ two (ih₁ one h : R j mid) : ∀ a b, R i a → _ → R i b)
    rcases last with ex | ⟨mid,h₁,h₂⟩
    · have done := ih₁ ex carry
      cases out <;> simpa [End,left,Flow.leftInput,Flow.fromLeft] using done
    · have done := ih₂ h₂ (ih₁ h₁ carry : R j mid)
      cases out <;> simpa [End,right,Flow.rightInput,Flow.fromRight] using done

end OpenTuring.Compiler.Lexical
