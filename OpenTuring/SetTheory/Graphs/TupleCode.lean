module
public import OpenTuring.SetTheory.Graphs.ModelMultimap

/-! Fixed finite products as actual sets. Fixed arity is enough to encode a
finite relational language whose elements themselves are internal syntax. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def tupleCode : {n : Nat} → (Fin n → V) → V
  | 0, _ => 0
  | n + 1, x => ⟨x 0, tupleCode (fun i : Fin n => x i.succ)⟩ₖ

noncomputable def tupleSpace (N : V) : Nat → V
  | 0 => {0}
  | n + 1 => N ×ˢ tupleSpace N n

noncomputable def tupleEntry : {n : Nat} → Fin n → V → V
  | _ + 1, i, p => Fin.cases (kpair.π₁ p) (fun j => tupleEntry j (kpair.π₂ p)) i

@[simp] theorem tupleEntry_code {n : Nat} (x : Fin n → V) (i : Fin n) :
    tupleEntry i (tupleCode x) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tupleEntry, tupleCode]
    · simpa [tupleEntry, tupleCode] using ih (fun j => x j.succ) j

theorem tupleCode_injective {n : Nat} : Function.Injective (tupleCode (V := V) (n := n)) := by
  intro x y same
  funext i
  simpa using congrArg (tupleEntry i) same

@[simp] theorem tupleCode_mem {n : Nat} (N : V) (x : Fin n → V) :
    tupleCode x ∈ tupleSpace N n ↔ ∀ i, x i ∈ N := by
  induction n with
  | zero => simp [tupleCode, tupleSpace]
  | succ n ih => simp [tupleCode, tupleSpace, ih, Fin.forall_fin_succ]

theorem mem_tupleSpace {n : Nat} {N p : V} (hp : p ∈ tupleSpace N n) :
    ∃ x : Fin n → V, (∀ i, x i ∈ N) ∧ p = tupleCode x := by
  induction n generalizing p with
  | zero =>
    have hp' : p = (0 : V) := by simpa [tupleSpace] using hp
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, hp'⟩
  | succ n ih =>
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨x, hx, rfl⟩ := ih hq
    refine ⟨Fin.cons a x, ?_, rfl⟩
    exact Fin.forall_fin_succ.mpr ⟨ha, hx⟩

theorem tupleEntry_definable {n : Nat} (i : Fin n) :
    ℒₛₑₜ-function₁[V] (tupleEntry i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change ℒₛₑₜ-function₁[V] kpair.π₁
      infer_instance
    · have inner := ih j
      change ℒₛₑₜ-function₁[V] (fun p => tupleEntry j (kpair.π₂ p))
      definability

end OpenTuring.SetTheory.Graph
