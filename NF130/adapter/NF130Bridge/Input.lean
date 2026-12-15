module
public import OpenTuring.Theory.NFU.Semantics
public import OpenTuring.SetTheory.Membership.Infinity
public import ConNF.NF.NFUCut

/-! Convert OpenTuring's de Bruijn comprehension to NFUCut's named schema,
including capture-avoiding updates, and transfer the internal Infinity axiom. -/
@[expose] public section
namespace NF130Bridge
open OpenTuring.Theory.NFU
open OpenTuring.Logic.Membership (pushValue)
open OpenTuring.SetTheory.Membership (AdjunctionInfinity)
open NFUCut (Fml Sat)

private def bind (f : Nat → Nat) (x : Nat) (i : Nat) : Nat :=
  if i = x then 0 else f i + 1

private theorem lookup {α : Type} (f : Nat → Nat) (ρ : Nat → α) (v : α) (x : Nat) :
    pushValue ρ v ∘ bind f x = Function.update (ρ ∘ f) x v := by
  funext i
  by_cases h : i = x
  · simp [bind,h,pushValue]
  · simp [bind,h,pushValue]

private def lower : Fml → (Nat → Nat) → Formula
  | .mem i j, f => .mem (f i) (f j)
  | .eq i j, f => .eq (f i) (f j)
  | .set i, f => .set (f i)
  | .neg p, f => .imp (lower p f) .bot
  | .and p q, f => .and (lower p f) (lower q f)
  | .all x p, f => .all (lower p (bind f x))

private theorem typed (p : Fml) (σ : Nat → Nat) (f : Nat → Nat) (τ : Nat → Int)
    (agree : τ ∘ f = fun i => (σ i : Int)) (h : p.strat σ = true) :
    StratifiedAt τ (lower p f) := by
  induction p generalizing f τ with
  | mem i j | eq i j =>
    have hi : τ (f i) = (σ i : Int) := congrFun agree i
    have hj : τ (f j) = (σ j : Int) := congrFun agree j
    simp only [Fml.strat,beq_iff_eq] at h
    simp only [lower,StratifiedAt,hi,hj]
    omega
  | set => trivial
  | neg p ih => exact ⟨ih f τ agree h, trivial⟩
  | and p q hp hq =>
    have both := Bool.and_eq_true_iff.mp h
    exact ⟨hp f τ agree both.1,hq f τ agree both.2⟩
  | all x p ih =>
    refine ⟨(σ x : Int),ih (bind f x) _ ?_ h⟩
    rw [lookup,agree]
    exact Function.update_eq_self _ _

variable {V : Type} {S : V → Prop} {E : V → V → Prop}

private theorem correct (S : V → Prop) (E : V → V → Prop) (p : Fml)
    (f : Nat → Nat) (ρ : Nat → V) :
    (lower p f).eval S E ρ ↔ Sat E S p (ρ ∘ f) := by
  induction p generalizing f ρ with
  | mem | eq | set => rfl
  | neg p ih => exact not_congr (ih f ρ)
  | and p q hp hq => exact and_congr (hp f ρ) (hq f ρ)
  | all x p ih =>
    refine forall_congr' fun a => ?_
    exact (ih (bind f x) (pushValue ρ a)).trans (by rw [lookup])

def asCut (model : SetModel S E) : NFUCut.Model V where
  mem := E
  isSet := S
  isSet_of_mem := model.member_set
  ext := model.extensional
  comp σ p x h ρ := by
    let τ := fun i => (σ i : Int)
    have str : Stratified (lower p (bind id x)) := by
      refine ⟨pushValue τ (τ x),typed p σ _ _ ?_ h⟩
      rw [lookup,Function.comp_id,Function.update_eq_self]
    obtain ⟨b,hb,spec⟩ := model.comprehension _ str ρ
    refine ⟨b,hb,fun a => (spec a).trans ?_⟩
    rw [correct,lookup,Function.comp_id]

/-- Every member of every internal numeral belongs to the given family:
the inductive property is itself represented by stratified comprehension.
No induction on external naturals is used here. -/
theorem infinity_of_adjunction [Nonempty V] (M : NFUCut.Model V)
    (inf : AdjunctionInfinity M.mem) : M.Infinity := by
  obtain ⟨F,h0,step,proper⟩ := inf
  let p := Fml.all 2 (Fml.imp (.mem 2 0) (.mem 2 1))
  obtain ⟨I,_,hI⟩ := M.comp (fun i => if i = 2 then 0 else 1) p 0 rfl (fun _ => F)
  have spec (n : V) : M.mem n I ↔ ∀ a, M.mem a n → M.mem a F := by
    rw [hI]
    simp [p, Sat, M.sat_imp]
  intro n hn hu
  apply proper M.univ M.mem_univ
  refine (spec n).mp (M.nat_ind ?_ ?_ hn) M.univ hu
  · apply (spec M.zero).mpr
    intro y hy
    rw [M.mem_zero.mp hy]
    exact h0 _ M.not_mem_emp
  · intro k hk
    apply (spec (M.succ k)).mpr
    intro y hy
    obtain ⟨z,b,hz,_,rfl⟩ := M.mem_succ.mp hy
    exact step z b _ ((spec k).mp hk z hz) (fun _ => M.mem_adj)

end NF130Bridge
