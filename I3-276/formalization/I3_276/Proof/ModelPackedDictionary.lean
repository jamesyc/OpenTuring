module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedTermSyntax
public import OpenTuring.Arithmetic.SchedulerMeasure
public import OpenTuring.Calculus.GuardedEquations.Search.Model.ModelScanConsume

open OpenTuring.Arithmetic.CodedVector (appendVector_cons appendVector_nil)
@[expose] public section

open OpenTuring

namespace I3_276.InternalDictionary

open OpenTuring.Calculus.RelationEquations OpenTuring.Equational.SearchProgram
open OpenTuring.Compiler.Source (definableAllCons)
open OpenTuring.Arithmetic.Machine.SourceCantor
open OpenTuring.Arithmetic.Machine.SourceWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A raw scanner starting at the specified word consumes one well-formed
internal token tree and stops on the specified tail. -/
def Reads (offset word tree tail : M) : Prop :=
  ClosedVector offset tree ∧ word = emitRaw tree tail offset

private theorem parse_all (offset count word : M) :
    ∃ ts tail, GuardedConsumes offset ts count 0 ∧ word = emitRaw ts tail offset := by
  let P := fun b : M => ∀ c w : M, c + w = b →
    ∃ ts tail, GuardedConsumes offset ts c 0 ∧ w = emitRaw ts tail offset
  have parsed : 𝚺ᴬ₁-Relation₄ (GuardedConsumes (M := M)) := guardedConsumes_definable
  have body : 𝚺ᴬ₁-Relation (fun (c w : M) =>
      ∃ ts tail, GuardedConsumes offset ts c 0 ∧ w = emitRaw ts tail offset) := by definability
  have predicate : 𝚷ᴬ_[2]-Predicate P := by
    have pos : 𝚷ᴬ_[2]-Relation (fun (c w : M) =>
      ∃ ts tail, GuardedConsumes offset ts c 0 ∧ w = emitRaw ts tail offset) := body.of_lt (by decide)
    have cond : 𝚺ᴬ_[2].Definable (fun v : Fin 3 → M => v 1 + v 0 = v 2) := by definability
    have concl := pos.retraction (![1,0] : Fin 2 → Fin 3)
    exact definableAllCons (definableAllCons (cond.imp (Γ := 𝚷) concl))
  have all := InductionOnHierarchy.order_induction_sigma 𝚷 2 predicate (fun budget ih => by
    intro c w bound
    by_cases zero : c = 0
    · subst c
      exact ⟨0, w, GuardedConsumes.empty _ _, (emitRaw_nil _ _).symm⟩
    let a := decodeLeft w
    let t := decodeLeft (decodeRight w)
    let r := decodeRight (decodeRight w)
    have positive : 0 < c := pos_iff_ne_zero.mpr zero
    have bound' : a + r ≤ w := (add_le_add (le_refl _) (decodeValue_bounds (decodeRight w)).2).trans (decode_sum_le w)
    have decrease : (c-1 + a) + r < budget := by
      rw [← bound, add_assoc]
      exact (add_le_add_right bound' _).trans_lt (add_lt_add_left (Arithmetic.pred_lt_self_of_pos positive) _)
    obtain ⟨ts,tail,valid,hr⟩ := ih _ decrease (c-1+a) r rfl
    let token : M := ⟪a,t+offset⟫
    have ok : offset ≤ t+offset := le_add_of_nonneg_left (Arithmetic.zero_le t)
    have head := GuardedConsumes.one offset token c positive (by simpa [token] using ok)
    have next : GuardedConsumes offset ts (c-1+π₁ token) 0 := by simpa [token] using valid
    have whole := head.append next
    refine ⟨token ∷ ts, tail, ?_, ?_⟩
    · simpa [appendVector_cons,appendVector_nil] using whole
    · rw [emitRaw_cons, ← hr]
      simp only [token, Arithmetic.pi₁_pair, Arithmetic.pi₂_pair, add_tsub_cancel_right, rawCons]
      simp only [a,t,r,pairValue_decode])
  exact all (count + word) count word rfl

theorem reads_total (offset word : M) : ∃ tree tail, Reads offset word tree tail :=
  parse_all offset 1 word

/-- The three ordinary scans follow right, left-right, and the remainder of
the second scan. The guarded scan reads the original word at offset three. -/
structure Choice (w : M) (f : Fin 4 → M) (afterA : M) : Prop where
  first : Reads 0 (decodeRight w) (f 0) afterA
  next : ∃ afterB afterC, Reads 0 (decodeRight (decodeLeft w)) (f 1) afterB ∧ Reads 0 afterB (f 2) afterC
  fourth : ∃ afterD, Reads 3 w (f 3) afterD

theorem ordinary_coverage {a b c : M} (ha : ClosedVector 0 a) (hb : ClosedVector 0 b)
    (hc : ClosedVector 0 c) (afterA : M) :
    ∃ w d, Choice w ![a,b,c,d] afterA := by
  let bc := emitRaw b (emitRaw c 0 0) 0
  let w := pairValue (pairValue 0 bc) (emitRaw a afterA 0)
  obtain ⟨d, tail, parsed⟩ := reads_total 3 w
  refine ⟨w, d, ?_, ?_, tail, parsed⟩
  · exact ⟨ha, (decode_pairValue _ _).2⟩
  · refine ⟨emitRaw c 0 0, 0, ⟨hb, ?_⟩, hc, rfl⟩
    simp [w, bc, decode_pairValue]

theorem guarded_coverage {d : M} (hd : ClosedVector 3 d) :
    ∃ w a b c afterA, Choice w ![a,b,c,d] afterA := by
  let w := emitRaw d 0 3
  obtain ⟨a, afterA, first⟩ := reads_total 0 (decodeRight w)
  obtain ⟨b, afterB, second⟩ := reads_total 0 (decodeRight (decodeLeft w))
  obtain ⟨c, afterC, third⟩ := reads_total 0 afterB
  exact ⟨w,a,b,c,afterA,first,⟨afterB,afterC,second,third⟩,0,hd,rfl⟩

end I3_276.InternalDictionary
