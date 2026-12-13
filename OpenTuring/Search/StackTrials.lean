module
public import OpenTuring.Arithmetic.NativePA.RegisterHalting
public import OpenTuring.Encoding.Pairing.ModelDecode

@[expose] public section
namespace OpenTuring.Search.StackTrials
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.NativePA OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelTransfer
open OpenTuring.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := model

noncomputable def item (a b i : V) : V := (betaA (PAM V) ⟨a⟩ ⟨b⟩ ⟨i⟩).raw

/-- Only the stack shape matters to scheduling. Formula validity is
unnecessary because a failed safety test already gives a halt. -/
def Shape (k n w h : V) : Prop :=
  (n = 0 ∧ w = 0 ∧ h = k) ∨
  ∃ l a b, n = l+1 ∧ item a b 0 = cantor k 0 ∧ item a b l = w ∧
    ∀ j < l, cantorRight (item a b (j+1)) = item a b j

theorem shape_defined : ℒₒᵣ-relation₄ (Shape (V := V)) := by
  let : ℒₒᵣ-function₃ (item (V := V)) :=
    function_raw (pa_definable_beta pam_models_PA (.proj 0) (.proj 1) (.proj 2))
  unfold Shape
  definability

private theorem append (a b n x : V) :
    ∃ c d : V, (∀ i < n, item c d i = item a b i) ∧ item c d n = x := by
  obtain ⟨c,d,prev,last⟩ :=
    pa_beta_extend (pam_models_PA (M := V)) ⟨a⟩ ⟨b⟩ ⟨n⟩ ⟨x⟩
  refine ⟨c.raw,d.raw,?_,congrArg PAM.raw last⟩
  intro i hi
  apply congrArg PAM.raw (prev ⟨i⟩ _)
  obtain ⟨s,pos,e⟩ := lt_iff_exists_add.mp hi
  obtain ⟨z,rfl⟩ := eq_succ_of_pos pos
  exact ⟨⟨z⟩,PAM.ext e.symm⟩

theorem bottom (k h : V) : Shape k 1 (cantor k 0) h := by
  obtain ⟨c,d,_,last⟩ := append 0 0 0 (cantor k 0)
  exact .inr ⟨0,c,d,by simp,last,last,by simp⟩

theorem push {k n w h : V} (pos : 0 < n) (s : Shape k n w h) (u h' : V) :
    Shape k (n+1) (cantor u w) h' := by
  obtain ⟨l,a,b,rfl,first,last,seq⟩ := s.resolve_left (fun bad => pos.ne' bad.1)
  obtain ⟨c,d,prev,top⟩ := append a b (l+1) (cantor u w)
  refine .inr ⟨l+1,c,d,rfl,(prev 0 (by simp)).trans first,top,?_⟩
  intro j hj
  rw [prev j hj]
  rcases (le_iff_lt_succ.mpr hj).eq_or_lt with rfl | lt
  · rw [top,cantorRight_pair,last]
  · rw [prev (j+1) (by simpa using lt),seq j lt]

theorem pop {k n w h : V} (s : Shape k (n+1) w h) :
    Shape k n (cantorRight w) (cantorLeft w) := by
  obtain ⟨l,a,b,same,first,rfl,seq⟩ := s.resolve_left (by simp)
  obtain rfl := add_right_cancel same
  rcases zero_or_succ n with rfl | ⟨n,rfl⟩
  · exact .inl ⟨rfl,by rw [first,cantorRight_pair],by rw [first,cantorLeft_pair]⟩
  · exact .inr ⟨n,a,b,rfl,first,(seq n (by simp)).symm,
      fun j hj => seq j (lt_trans hj (by simp))⟩

theorem nonempty {k n w h : V} (s : Shape k n w h) (hk : 2 ≤ k) (hn : 0 < n) :
    w ≠ 0 := by
  obtain ⟨l,a,b,rfl,first,last,seq⟩ := s.resolve_left (fun bad => hn.ne' bad.1)
  let : ℒₒᵣ-function₃ (item (V := V)) :=
    function_raw (pa_definable_beta pam_models_PA (.proj 0) (.proj 1) (.proj 2))
  have nz : ∀ j : V, j ≤ l → item a b j ≠ 0 := by
    refine OpenTuring.ArithmeticModel.induction (P := fun j => j ≤ l → item a b j ≠ 0) ?_ ?_ ?_
    · definability
    · intro _
      rw [first]
      exact ne_of_gt (lt_of_lt_of_le (by simp) (le_trans hk (le_cantor_left _ _)))
    · intro j ih bound zero
      have lt := succ_le_iff_lt.mp bound
      have edge := seq j lt
      rw [zero,← cantor_zero (V := V),cantorRight_pair] at edge
      exact ih lt.le edge.symm
  exact last ▸ nz l le_rfl

theorem push_many {k n w h : V} (pos : 0 < n) (s : Shape k n w h) (xs : List V) :
    ∃ m, n ≤ m ∧ Shape k m (xs.foldr cantor w) h := by
  induction xs with
  | nil => exact ⟨n,le_rfl,s⟩
  | cons x xs ih =>
    obtain ⟨m,le,shape⟩ := ih
    exact ⟨m+1,le_trans le (by simp),push (lt_of_lt_of_le pos le) shape x h⟩

end OpenTuring.Search.StackTrials
