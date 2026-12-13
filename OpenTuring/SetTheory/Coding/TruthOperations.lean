module
public import OpenTuring.SetTheory.Coding.TruthSupport

@[expose] public section

open OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Coding.SetAssignments

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem SameExcept.of_agree {d i g h : V} (hi : i ∈ d) (gU : g ∈ assignments d) (hU : h ∈ assignments d)
    (agree : Agree E i g h) : SameExcept d i g h := by
  let ops := OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V)
  obtain ⟨f, gCode⟩ := (is_map_iff_encodes ops).mp ((mem_universe _ _).mp gU)
  obtain ⟨k, hCode⟩ := (is_map_iff_encodes ops).mp ((mem_universe _ _).mp hU)
  intro x hx different y
  let label : Domain E d := ⟨x, hx⟩
  let changed : Domain E d := ⟨i, hi⟩
  have differentLabel : label ≠ changed := fun eq => different (congrArg Subtype.val eq)
  have keep := agree.preserves ops gCode hCode differentLabel
  exact (gCode.at_iff label y).trans ((by rw [keep] :
    (f label).val = y ↔ (k label).val = y).trans (hCode.at_iff label y).symm)

theorem replace_assignment_value {d g i value : V} (gU : g ∈ assignments d)
    (iD : i ∈ d) (valueD : value ∈ d) :
    ∃ h ∈ assignments d, At E h i value ∧ Agree E i g h := by
  classical
  let ops := OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V)
  let label : Domain E d := ⟨i, iD⟩
  obtain ⟨f, code⟩ := (is_map_iff_encodes ops).mp ((mem_universe d g).mp gU)
  obtain ⟨h, changed, stays⟩ := code.replace ops label ⟨value, valueD⟩
  refine ⟨h, (mem_universe d h).mpr ((is_map_iff_encodes ops).mpr ⟨_, changed⟩), ?_, stays⟩
  exact (changed.at_iff label _).mpr (by simp [OpenTuring.Store.set])

theorem generated_respects_values {d R g h : V}
    (has : R ∈ generated d (assignments d)) (gU : g ∈ assignments d) (hU : h ∈ assignments d)
    (values : ∀ x ∈ d, ∀ y, At E g x y ↔ At E h x y) :
    g ∈ R ↔ h ∈ R := by
  obtain ⟨n, hn, ignores⟩ := generated_hasClockBound d R has
  exact ignores n hn (mem_irrefl n) g gU h hU (fun x hx _ => values x hx)

end OpenTuring.SetTheory.Coding.SetAssignments
