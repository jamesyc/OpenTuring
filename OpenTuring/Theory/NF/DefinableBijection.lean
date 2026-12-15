module
public import OpenTuring.Theory.NF.Closure

/-! A definable injection from the universe into an internal subset yields a
definable bijection onto that subset. The proof constructs the least internal
collection closed under the injection, then uses its one-step decomposition. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop}

theorem SetModel.bijection_of_definable_injection (model : SetModel E)
    (target : V) (f : V → V)
    (defined : Definable E (fun _ : Fin 2 => 0) (fun args => f (args 0) = args 1))
    (injective : ∀ x y, f x = f y → x = y) (into : ∀ x, E (f x) target) :
    ∃ bijection : V → V,
      (∀ x, E (bijection x) target) ∧
      (∀ x y, bijection x = bijection y → x = y) ∧
      (∀ y, E y target → ∃ x, bijection x = y) ∧
      Definable E (fun _ : Fin 2 => 0) (fun args => bijection (args 0) = args 1) := by
  classical
  letI := model.nonempty
  have outside : Definable E (fun _ : Fin 1 => 0) (fun args => ¬E (args 0) target) :=
    (Definable.mem_parameter 0 target).not
  obtain ⟨seed, seedSpec⟩ := outside.set_exists model (P := fun x => ¬E x target)
  obtain ⟨closure, generated⟩ := model.generated_exists (R := fun x y => f x = y) defined seed
  have f_closed (x : V) (hx : E x closure) : E (f x) closure := generated.closed x (f x) hx rfl
  let g : V → V := fun x => if E x closure then f x else x
  have g_into (x : V) : E (g x) target := by
    by_cases hx : E x closure
    · simpa [g, hx] using into x
    · have targetMember : E x target := Classical.byContradiction (fun no =>
        hx (generated.includes x ((seedSpec x).mpr no)))
      simpa [g, hx] using targetMember
  have g_injective : ∀ x y, g x = g y → x = y := by
    intro x y same
    by_cases hx : E x closure <;> by_cases hy : E y closure
    · exact injective x y (by simpa [g, hx, hy] using same)
    · have value : f x = y := by simpa [g, hx, hy] using same
      exact (hy (value ▸ f_closed x hx)).elim
    · have value : x = f y := by simpa [g, hx, hy] using same
      exact (hx (value.symm ▸ f_closed y hy)).elim
    · simpa [g, hx, hy] using same
  have g_onto : ∀ y, E y target → ∃ x, g x = y := by
    intro y hy
    by_cases member : E y closure
    · rcases (model.generated_oneStep defined generated y).mp member with seedMember | ⟨x, hx, same⟩
      · exact ((seedSpec y).mp seedMember hy).elim
      · exact ⟨x, by simpa [g, hx] using same⟩
    · exact ⟨y, by simp [g, member]⟩
  refine ⟨g, g_into, g_injective, g_onto, ?_⟩
  have member : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) closure) :=
    Definable.mem_parameter 0 closure
  have equal : Definable E (fun _ : Fin 2 => 0) (fun args => args 0 = args 1) :=
    Definable.eq 0 1 rfl
  apply ((member.and defined).or (member.not.and equal)).congr
  intro args
  by_cases h : E (args 0) closure <;> simp [h, g]

end OpenTuring.Theory.NF
