module
public import I0_387.Source.AxiomOrder
public import OpenTuring.Calculus.SevenHead.Generic.RestrictedImplication

@[expose] public section

/-! The seven native deduction rules, parametrized by the two distinguished
codes. The AX head order and guard bracketing can be changed on any proof.
The induction here is on ordinary finite derivations. -/
namespace I0_387.Source
open AX
variable {α : Type} (K : Constructors α) (truth choice rank : α)

def axHeads (newOrder : Bool) (a b c x : α) :=
  if newOrder then reorder (heads K a b c x) else heads K a b c x
def axGuard (newOrder : Bool) (a b c : α) :=
  if newOrder then newBundle K (factors K a b c) else oldBundle K (factors K a b c)

inductive Derives (newOrder : Bool) : α → Prop where
  | zero : Derives newOrder truth
  | choiceAx : Derives newOrder choice
  | rankAx : Derives newOrder rank
  | head (a b c x : α) {f} : f ∈ axHeads K newOrder a b c x → Derives newOrder f
  | guard (a b c : α) : c ≠ a → c ≠ b → Derives newOrder (axGuard K newOrder a b c)
  | gen (a : α) {f} : Derives newOrder f → Derives newOrder (K.all a f)
  | mp {a b} : Derives newOrder a → Derives newOrder (K.imp a b) → Derives newOrder b

private theorem mem_heads {o : Bool} {a b c x f : α} :
    f ∈ axHeads K o a b c x ↔ f ∈ heads K a b c x := by
  cases o
  · rfl
  · exact (reorder_perm K a b c x).mem_iff

private theorem implicational {o : Bool} {f} (proof : Implicational.Proof K.imp [] f) :
    Derives K truth choice rank o f := by
  let P := Derives K truth choice rank o
  have basis := OpenTuring.Calculus.SevenHead.RestrictedImplication.ofSingle (P := P) K.imp Derives.mp
    fun a b c d => Derives.head c d a b ((mem_heads K).mpr (by simp [heads]))
  exact Implicational.applyClosed proof P (fun a b => (OpenTuring.Calculus.SevenHead.RestrictedImplication.k basis a b).down)
    (fun a b c => (OpenTuring.Calculus.SevenHead.RestrictedImplication.s basis a b c).down) (fun p q => .mp q p)

theorem guard_convert {i j : Bool} (a b c : α) (ha : c ≠ a) (hb : c ≠ b) :
    Derives K truth choice rank j (axGuard K i a b c) := by
  have source := Derives.guard (K := K) (truth := truth) (choice := choice)
    (rank := rank) (newOrder := j) a b c ha hb
  cases i <;> cases j
  · exact source
  · exact .mp source (implicational K truth choice rank (new_to_old K _))
  · exact .mp source (implicational K truth choice rank (old_to_new K _))
  · exact source

/-- Substitute fixed native proofs for the two distinguished axioms and
translate all the common rules, including the literal AX reorder. -/
theorem transport {j i : Bool} {choice' rank' f : α}
    (choiceProof : Derives K truth choice' rank' j choice)
    (rankProof : Derives K truth choice' rank' j rank)
    (d : Derives K truth choice rank i f) : Derives K truth choice' rank' j f := by
  induction d with
  | zero => exact .zero
  | choiceAx => exact choiceProof
  | rankAx => exact rankProof
  | head a b c x h => exact .head a b c x ((mem_heads K).mpr ((mem_heads K).mp h))
  | guard a b c ha hb => exact guard_convert K truth choice' rank' a b c ha hb
  | gen a _ ih => exact .gen a ih
  | mp _ _ a ab => exact .mp a ab

theorem ax_order_irrelevant (f : α) :
    Derives K truth choice rank false f ↔ Derives K truth choice rank true f :=
  ⟨transport K truth choice rank .choiceAx .rankAx, transport K truth choice rank .choiceAx .rankAx⟩

end I0_387.Source
