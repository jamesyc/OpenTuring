module

public import OpenTuring.SetTheory.StandardNaturals
public import OpenTuring.Logic.Membership.TheorySemantics
public import OpenTuring.Theory.ZF.Basic

open OpenTuring.SetTheory.Axioms

open OpenTuring.Logic.Membership

/-! The membership relation on Mathlib's cumulative hierarchy is a model of
the exact axioms (including both schemas) used by Chang's ZF statement. -/

@[expose] public section

namespace OpenTuring.Theory.ZF

open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Standard
private abbrev Z := ZFSet.{0}
private abbrev elem (x y : Z) := x ∈ y

theorem standardInductive_iff (a : ZFSet.{0}) :
    Inductive (· ∈ ·) a ↔ ∅ ∈ a ∧ ∀ x ∈ a, insert x x ∈ a := by
  have zero (z : Z) : OpenTuring.SetTheory.Arithmetic.Empty elem z ↔ z = ∅ := by
    constructor
    · intro h; exact ZFSet.ext fun x => ⟨fun hx => (h x hx).elim, fun hx => (ZFSet.notMem_empty _ hx).elim⟩
    · rintro rfl; exact fun x => ZFSet.notMem_empty x
  have succ (x y : Z) : Succ elem x y ↔ y = insert x x := by
    constructor
    · intro h; exact ZFSet.ext fun z => (h z).trans (or_comm.trans ZFSet.mem_insert_iff.symm)
    · rintro rfl z; exact ZFSet.mem_insert_iff.trans or_comm
  change ( (∃ z, OpenTuring.SetTheory.Arithmetic.Empty elem z ∧ z ∈ a) ∧
    ∀ x ∈ a, ∃ y, Succ elem x y ∧ y ∈ a) ↔ _
  simp [zero, succ]

theorem natSetOmega_isOmega : Omega (· ∈ ·) natSetOmega := by
  constructor
  · rw [standardInductive_iff]
    refine ⟨ZFSet.mem_range.mpr ⟨0, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hx
    exact ZFSet.mem_range.mpr ⟨n+1, rfl⟩
  · intro a h x hx
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨hz, hs⟩ := (standardInductive_iff a).mp h
    clear hx
    induction n with
    | zero => exact hz
    | succ n ih => exact hs _ ih

private theorem fixed_valid (p : Formula) (hp : FixedAxiom p) (s : Nat → Z) :
    eval elem p s := by
  rcases hp with h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · exact fun _ => rfl
  · exact fun _ _ h => h.symm
  · exact fun _ _ _ h k => h.trans k
  · change ∀ a b c d : Z, a = c → b = d → a ∈ b → c ∈ d
    rintro _ _ _ _ rfl rfl h; exact h
  · intro a b h k; exact ZFSet.ext fun x => ⟨h x, k x⟩
  · exact ⟨∅, fun x => ZFSet.notMem_empty x⟩
  · intro a b; exact ⟨{a,b}, fun _ => ⟨ZFSet.mem_pair.mp, ZFSet.mem_pair.mpr⟩⟩
  · intro a; exact ⟨ZFSet.sUnion a, fun _ => ⟨ZFSet.mem_sUnion.mp, ZFSet.mem_sUnion.mpr⟩⟩
  · intro a; exact ⟨ZFSet.powerset a, fun _ => ⟨ZFSet.mem_powerset.mp, ZFSet.mem_powerset.mpr⟩⟩
  · refine ⟨natSetOmega, ?_⟩
    simpa only [fixedOmega, eval, pushValue, Omega, Inductive, OpenTuring.SetTheory.Arithmetic.Empty,
      Succ, iff_def, elem] using natSetOmega_isOmega
  · intro a ⟨x, hx⟩
    have ha : a ≠ ∅ := fun e => ZFSet.notMem_empty x (e ▸ hx)
    obtain ⟨y, hy, hd⟩ := ZFSet.regularity a ha
    exact ⟨y, hy, fun z hzy hza => ZFSet.notMem_empty z (hd ▸ ZFSet.mem_inter.mpr ⟨hza, hzy⟩)⟩

private theorem prefix_valid {p : Formula} (n : Nat) (h : ∀ s : Nat → Z, eval elem p s) :
    ∀ s : Nat → Z, eval elem (allPrefix n p) s := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun s x => ih (pushValue s x)

private theorem separation_valid (body : Formula) (n : Nat) (s : Nat → Z) :
    eval elem (separationSchema n body) s := by
  apply prefix_valid
  intro s a
  let P (x : Z) := eval elem body (pushValue s x)
  refine ⟨a.sep P, fun x => ?_⟩
  have henv : pushValue (pushValue (pushValue s a) (a.sep P)) x ∘ sepIndex = pushValue s x := by
    funext i; cases i <;> rfl
  have he := OpenTuring.Logic.Membership.eval_rename elem body sepIndex (pushValue (pushValue (pushValue s a) (a.sep P)) x)
  rw [henv] at he
  exact ⟨fun h => ⟨(ZFSet.mem_sep.mp h).1, he.mpr (ZFSet.mem_sep.mp h).2⟩,
         fun ⟨ha,hp⟩ => ZFSet.mem_sep.mpr ⟨ha,he.mp hp⟩⟩

private theorem replacement_valid (body : Formula) (n : Nat) (s : Nat → Z) :
    eval elem (replacementSchema n body) s := by
  classical
  apply prefix_valid
  intro s hf a
  let P (x y : Z) := eval elem body (pushValue (pushValue s y) x)
  have ha (x y z : Z) :
      eval elem (rename repAIndex body) (pushValue (pushValue (pushValue s x) y) z) ↔ P x y := by
    rw [OpenTuring.Logic.Membership.eval_rename]; apply Iff.of_eq; apply congrArg (eval elem body)
    funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
  have hb (x y z : Z) :
      eval elem (rename repBIndex body) (pushValue (pushValue (pushValue s x) y) z) ↔ P x z := by
    rw [OpenTuring.Logic.Membership.eval_rename]; apply Iff.of_eq; apply congrArg (eval elem body)
    funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
  have hc (y z x : Z) : eval elem (rename repCIndex body)
      (pushValue (pushValue (pushValue (pushValue s a) y) z) x) ↔ P x z := by
    rw [OpenTuring.Logic.Membership.eval_rename]; apply Iff.of_eq; apply congrArg (eval elem body)
    funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
  have unique (x y z : Z) (hy : P x y) (hz : P x z) : y = z :=
    hf x y z ((ha x y z).mpr hy) ((hb x y z).mpr hz)
  let d := a.sep (fun x => ∃ y, P x y)
  have outputs (x : d) : ∃ y, P x.1 y := (ZFSet.mem_sep.mp x.2).2
  let f (x : d) : Z := Classical.choose (outputs x)
  let image := ZFSet.range f
  refine ⟨image, fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨x.1, (ZFSet.mem_sep.mp x.2).1, (hc image (f x) x.1).mpr (Classical.choose_spec (outputs x))⟩
  · rintro ⟨x, hx, hz⟩
    have hp := (hc image z x).mp hz
    let t : d := ⟨x, ZFSet.mem_sep.mpr ⟨hx,z,hp⟩⟩
    exact ZFSet.mem_range.mpr ⟨t, unique x (f t) z (Classical.choose_spec (outputs t)) hp⟩

/-- The standard cumulative hierarchy validates all axioms and every finite-parameter instance. -/
theorem standardModel : Model (fun x y : ZFSet.{0} => x ∈ y) := by
  rintro p (hp | ⟨n,b,_,rfl⟩ | ⟨n,b,_,rfl⟩) s
  · exact fixed_valid p hp s
  · exact separation_valid b n s
  · exact replacement_valid b n s

end OpenTuring.Theory.ZF
