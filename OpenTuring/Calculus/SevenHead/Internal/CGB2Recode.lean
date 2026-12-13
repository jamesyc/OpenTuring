module
public import OpenTuring.Arithmetic.TableRecursion
public import OpenTuring.Calculus.SevenHead.Internal.Codes
public import OpenTuring.Encoding.Pairing.UnpairGraph

open OpenTuring.Arithmetic.Definability (graphValue_spec)
open OpenTuring.Encoding.Pairing (modelCantor modelCantor_left_le modelCantor_right_le modelCantor_unique modelCantor_zero modelUnpairLeft modelUnpairLeft_pair modelUnpairRight modelUnpairRight_pair unpairLeftGraph unpairLeftGraph_total unpairRightGraph unpairRightGraph_total)
@[expose] public section

namespace OpenTuring.Internal.CGB2Recode
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The four-tag native code convention: implication, universal quantification,
negative reversed membership and inequality have offsets 4, 5, 6 and 7. -/
noncomputable def node (tag : Nat) (a b : V) : V := 4 * cantor a b + tag

def nodeGraph (tag : Nat) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out a b. ∃ pair, !cantorDef pair a b ∧ out = 4 * pair + ↑tag”

instance node_defined (tag : Nat) : 𝚺ᴬ₁-Function₂ (node (V := V) tag) via nodeGraph tag :=
  .mk fun v => by simp [nodeGraph,node,numeral_eq_natCast]

instance node_definable (tag : Nat) : 𝚺ᴬ₁-Function₂ (node (V := V) tag) :=
  (node_defined tag).to_definable

private theorem modelCantor_eq (a b : V) : modelCantor a b = cantor a b :=
  (modelCantor_unique a b (cantor a b) (two_mul_cantor a b)).symm

private instance left_defined :
    𝚺ᴬ₁-Function₁ (modelUnpairLeft (M := V)) via unpairLeftGraph :=
  .mk fun v => by
    exact graphValue_spec unpairLeftGraph unpairLeftGraph_total (v 0) ![v 1]

private instance right_defined :
    𝚺ᴬ₁-Function₁ (modelUnpairRight (M := V)) via unpairRightGraph :=
  .mk fun v => by
    exact graphValue_spec unpairRightGraph unpairRightGraph_total (v 0) ![v 1]

noncomputable def left (n : V) : V := modelUnpairLeft (n / 4)
noncomputable def right (n : V) : V := modelUnpairRight (n / 4)

open Classical in
noncomputable def step (n past : V) : V :=
  if n = 0 then 0 else if n = 1 then 2 else
  if n % 4 = 0 then node 4 past.[left n] past.[right n] else
  if n % 4 = 1 then node 4 (node 6 (right n) (left n)) 2 else
  if n % 4 = 2 then node 5 past.[left n] (right n) else
  node 4 (node 7 (left n) (right n)) 2

def stepGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out n past. (n = 0 ∧ out = 0) ∨ (n = 1 ∧ out = 2) ∨
    (n ≠ 0 ∧ n ≠ 1 ∧ ∃ q tag a b, !divDef q n 4 ∧ !remDef tag n 4 ∧
      !unpairLeftGraph a q ∧ !unpairRightGraph b q ∧
      ((tag = 0 ∧ ∃ va vb, !nthDef va past a ∧ !nthDef vb past b ∧ !(nodeGraph 4) out va vb) ∨
       (tag = 1 ∧ ∃ atom, !(nodeGraph 6) atom b a ∧ !(nodeGraph 4) out atom 2) ∨
       (tag = 2 ∧ ∃ va, !nthDef va past a ∧ !(nodeGraph 5) out va b) ∨
       (tag ≠ 0 ∧ tag ≠ 1 ∧ tag ≠ 2 ∧ ∃ atom, !(nodeGraph 7) atom a b ∧ !(nodeGraph 4) out atom 2)))”

instance step_defined : 𝚺ᴬ₁-Function₂ (step (V := V)) via stepGraph := .mk fun v => by
  by_cases h0 : v 1 = 0
  · simp [stepGraph,step,h0]
  by_cases h1 : v 1 = 1
  · simp [stepGraph,step,h1]
  by_cases t0 : v 1 % 4 = 0
  · simp [stepGraph,step,h0,h1,t0,left,right]
  by_cases t1 : v 1 % 4 = 1
  · simp [stepGraph,step,h0,h1,t1,left,right]
  by_cases t2 : v 1 % 4 = 2 <;>
    simp [stepGraph,step,h0,h1,t0,t1,t2,left,right]

/-- Total internal structural recoding. The two exceptional source codes
are interpreted by native truth (0) and falsity (2), so the degenerate source
implication `imp 0 0 = 0` is handled by logical equivalence. -/
noncomputable def recode : V → V := TableRecursion.result step_defined

def graph : 𝚺ᴬ₁.Semisentence 2 := TableRecursion.resultGraph stepGraph

instance recode_defined : 𝚺ᴬ₁-Function₁ (recode (V := V)) via graph :=
  TableRecursion.result_defined step_defined

instance recode_definable : 𝚺ᴬ₁-Function₁ (recode (V := V)) := recode_defined.to_definable

@[simp] theorem recode_zero : recode (0 : V) = 0 := by
  rw [recode,TableRecursion.result_eq]
  simp [step]

@[simp] theorem recode_one : recode (1 : V) = 2 := by
  rw [recode,TableRecursion.result_eq]
  simp [step]

private theorem left_tag (a b tag : V) (small : tag < 4) :
    left (4 * cantor a b + tag) = a := by
  rw [left,div_mul_add' _ _ small,←modelCantor_eq,modelUnpairLeft_pair]

private theorem right_tag (a b tag : V) (small : tag < 4) :
    right (4 * cantor a b + tag) = b := by
  rw [right,div_mul_add' _ _ small,←modelCantor_eq,modelUnpairRight_pair]

private theorem cantor_left_le (a b : V) : a ≤ cantor a b := by
  rw [←modelCantor_eq]
  exact modelCantor_left_le a b

private theorem cantor_right_le (a b : V) : b ≤ cantor a b := by
  rw [←modelCantor_eq]
  exact modelCantor_right_le a b

theorem cantor_zero_iff (a b : V) : cantor a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro zero
    exact ⟨nonpos_iff_eq_zero.mp (zero ▸ cantor_left_le a b),
      nonpos_iff_eq_zero.mp (zero ▸ cantor_right_le a b)⟩
  · rintro ⟨rfl,rfl⟩
    rw [←modelCantor_eq,modelCantor_zero]

theorem imp_zero_iff (a b : V) : imp a b = 0 ↔ a = 0 ∧ b = 0 := by
  simp [imp,cantor_zero_iff]

private theorem imp_ne_one (a b : V) : imp a b ≠ 1 := by
  intro eq
  have tagged := congrArg (fun n : V => n % 4) eq
  simpa [imp] using tagged

private theorem imp_children_lt {a b : V} (nonzero : a ≠ 0 ∨ b ≠ 0) :
    a < imp a b ∧ b < imp a b := by
  have positive : 0 < cantor a b := pos_iff_ne_zero.mpr (by
    intro zero
    obtain ⟨ha,hb⟩ := (cantor_zero_iff a b).mp zero
    exact nonzero.elim (fun h => h ha) (fun h => h hb))
  have growth : cantor a b < 4 * cantor a b := by
    exact lt_mul_of_one_lt_left positive (by simp)
  exact ⟨(cantor_left_le a b).trans_lt growth,(cantor_right_le a b).trans_lt growth⟩

theorem recode_imp {a b : V} (nonzero : a ≠ 0 ∨ b ≠ 0) :
    recode (imp a b) = node 4 (recode a) (recode b) := by
  have h0 : imp a b ≠ 0 := by
    intro h
    obtain ⟨ha,hb⟩ := (imp_zero_iff a b).mp h
    exact nonzero.elim (fun h => h ha) (fun h => h hb)
  have bounds := imp_children_lt nonzero
  rw [recode,TableRecursion.result_eq,step,ite_eq_right h0,ite_eq_right (imp_ne_one a b)]
  rw [show imp a b % 4 = 0 by simp [imp],ite_eq_left rfl]
  have l : left (imp a b) = a := by simpa [imp] using left_tag a b 0 (by simp)
  have r : right (imp a b) = b := by simpa [imp] using right_tag a b 0 (by simp)
  rw [l,r,TableRecursion.table_lookup step_defined bounds.1,
    TableRecursion.table_lookup step_defined bounds.2]

theorem recode_mem {a b : V} (nonzero : a ≠ 0 ∨ b ≠ 0) :
    recode (mem a b) = node 4 (node 6 b a) 2 := by
  have h0 : mem a b ≠ 0 := by simp [mem]
  have h1 : mem a b ≠ 1 := by
    intro eq
    have zero : imp a b = 0 := by simpa [mem,imp] using eq
    obtain ⟨ha,hb⟩ := (imp_zero_iff a b).mp zero
    exact nonzero.elim (fun h => h ha) (fun h => h hb)
  rw [recode,TableRecursion.result_eq,step,ite_eq_right h0,ite_eq_right h1]
  have tag : mem a b % 4 = 1 := by simp [mem]
  rw [tag,ite_eq_right (by simp),ite_eq_left rfl]
  rw [show left (mem a b) = a from left_tag a b 1 (by simp),
    show right (mem a b) = b from right_tag a b 1 (by simp)]

@[simp] theorem recode_all (x a : V) : recode (all x a) = node 5 (recode a) x := by
  have h0 : all x a ≠ 0 := by simp [all]
  have tag : all x a % 4 = 2 := by
    simp [all,mod_eq_self_of_lt (show (2 : V) < 4 from Exponential.two_lt_four)]
  have h1 : all x a ≠ 1 := by
    intro eq
    have tagged := congrArg (fun n : V => n % 4) eq
    rw [tag] at tagged
    simp at tagged
  have below : a < all x a :=
    (cantor_left_le a x).trans_lt (lt_of_le_of_lt (le_four_mul _) (by simp [all]))
  rw [recode,TableRecursion.result_eq,step,ite_eq_right h0,ite_eq_right h1,tag]
  rw [ite_eq_right (by simp),ite_eq_right (by simp),ite_eq_left rfl]
  rw [show left (all x a) = a from left_tag a x 2 Exponential.two_lt_four,
    show right (all x a) = x from right_tag a x 2 Exponential.two_lt_four,
    TableRecursion.table_lookup step_defined below]

@[simp] theorem recode_eq (a b : V) : recode (eqc a b) = node 4 (node 7 a b) 2 := by
  have h0 : eqc a b ≠ 0 := by simp [eqc]
  have tag : eqc a b % 4 = 3 := by
    simp [eqc,mod_eq_self_of_lt (show (3 : V) < 4 from Exponential.three_lt_four)]
  have h1 : eqc a b ≠ 1 := by
    intro eq
    have tagged := congrArg (fun n : V => n % 4) eq
    rw [tag] at tagged
    norm_num at tagged
  rw [recode,TableRecursion.result_eq,step,ite_eq_right h0,ite_eq_right h1,tag]
  rw [ite_eq_right (by norm_num),ite_eq_right (by norm_num),ite_eq_right (by norm_num)]
  rw [show left (eqc a b) = a from left_tag a b 3 Exponential.three_lt_four,
    show right (eqc a b) = b from right_tag a b 3 Exponential.three_lt_four]

end OpenTuring.Internal.CGB2Recode
