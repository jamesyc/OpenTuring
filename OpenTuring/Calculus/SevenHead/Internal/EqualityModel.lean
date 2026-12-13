module
public import OpenTuring.Calculus.SevenHead.Internal.Model
public import OpenTuring.Calculus.SevenHead.Generic.Equality
@[expose] public section
/-! # The defined equality in a model

The backward-transport lemmas of `OpenTuring.Calculus.SevenHead.Equality` need the gate's label (the
code of the hull relation) and an auxiliary label to differ from the labels
involved; in a model of arithmetic codes exceed their labels, so the relation's
code and its successor will do. -/
namespace OpenTuring.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.SevenHead.Generic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma lt_mem_left (a b : V) : a < mem a b :=
  lt_of_le_of_lt (le_trans (le_cantor_left a b) (le_four_mul _)) (by simp [mem])

lemma lt_mem_right (a b : V) : b < mem a b :=
  lt_of_le_of_lt (le_trans (le_cantor_right a b) (le_four_mul _)) (by simp [mem])

/-- Both arguments of `cand` are bounded by it. -/
lemma left_le_cand (a b : V) : a ≤ cand a b :=
  le_trans (left_le_imp a (cneg b)) (left_le_imp _ 1)

lemma right_le_cand (a b : V) : b ≤ cand a b :=
  le_trans (left_le_imp b 1) (le_trans (right_le_imp a (cneg b)) (left_le_imp _ 1))

private lemma equalityCodeBounds (a b : V) : a < eqc a b ∧ b < eqc a b := by
  have higherTag : mem a b < eqc a b := by simp [mem, eqc]
  exact ⟨(lt_mem_left a b).trans higherTag, (lt_mem_right a b).trans higherTag⟩

private lemma membershipMatrixBounds (a b : V) {w atom : V} (hw : w < atom) :
    a < (codes : Codes V).membershipMatrix a b atom ∧
      b < (codes : Codes V).membershipMatrix a b atom ∧
      w < (codes : Codes V).membershipMatrix a b atom := by
  obtain ⟨ha, hb⟩ := equalityCodeBounds a b
  have equalityBound : eqc a b ≤ (codes : Codes V).membershipMatrix a b atom := left_le_imp _ _
  exact ⟨ha.trans_le equalityBound, hb.trans_le equalityBound, hw.trans_le (right_le_imp _ _)⟩

variable {D : 𝚺ᴬ₁.Semisentence 1}

/-- Backward transport in the second argument of membership. -/
theorem ProvRules.backIn (h : ProvRules D V) (a b w : V) (hab : a ≠ b) (haw : a ≠ w) :
    h.sys.Prov (h.sys.imp (h.sys.eq a b) (h.sys.imp (h.sys.mem w b) (h.sys.mem w a))) := by
  let matrix := (codes : Codes V).membershipMatrix a b (mem w a)
  obtain ⟨ha, hb, hw⟩ := membershipMatrixBounds a b (lt_mem_left w a)
  have fresh : matrix < matrix + 1 := lt_add_one _
  exact h.sys.backIn a b w (matrix + 1) hab haw ha.ne' hb.ne' hw.ne'
    (ne_of_lt fresh) (ne_of_gt (ha.trans fresh)) (ne_of_gt (hb.trans fresh))
    (ne_of_gt (hw.trans fresh))

/-- Backward transport in the first argument of membership. -/
theorem ProvRules.backOut (h : ProvRules D V) (a b w : V) (hab : a ≠ b) (haw : a ≠ w) :
    h.sys.Prov (h.sys.imp (h.sys.eq a b) (h.sys.imp (h.sys.mem b w) (h.sys.mem a w))) := by
  let matrix := (codes : Codes V).membershipMatrix a b (mem a w)
  obtain ⟨ha, hb, hw⟩ := membershipMatrixBounds a b (lt_mem_right a w)
  have fresh : matrix < matrix + 1 := lt_add_one _
  exact h.sys.backOut a b w (matrix + 1) hab haw ha.ne' hb.ne' hw.ne'
    (ne_of_lt fresh) (ne_of_gt (ha.trans fresh)) (ne_of_gt (hb.trans fresh))
    (ne_of_gt (hw.trans fresh))

/-- The calculus with the defined equality binding `z`. -/
noncomputable def ProvRules.eqLogic (h : ProvRules D V) (z : V) : EqLogic V :=
  h.sys.toEqLogic z
    (fun a b w hab haw _ => h.backIn a b w hab haw)
    (fun a b w hab haw _ => h.backOut a b w hab haw)

end OpenTuring.Internal
