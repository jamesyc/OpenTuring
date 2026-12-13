module
public import OpenTuring.FirstOrder.MembershipEquivalence
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Fin.Basic
public import Init.Ext

@[expose] public section
namespace OpenTuring.FirstOrder.MembershipFragment

variable {D : Type*}

def Elementary (E : D → D → Prop) (j : D → D) : Prop :=
  ∀ {n : Nat} (formula : Formula n) (v : Fin n → D),
    formula.eval E v ↔ formula.eval E (j ∘ v)

theorem Elementary.mem_iff {E : D → D → Prop} {j : D → D}
    (map : Elementary E j) (x y : D) : E x y ↔ E (j x) (j y) := by
  let args : Fin 2 → D := Fin.cases x (fun _ : Fin 1 => y)
  exact map (.mem 0 1 : Formula 2) args

def Formula.restrictTo : {n : Nat} → Formula n → Formula (n + 1)
  | _, .mem i k => .mem i.castSucc k.castSucc
  | _, .eq i k => .eq i.castSucc k.castSucc
  | _, .bot => .bot
  | _, .imp a b => .imp a.restrictTo b.restrictTo
  | n, .ex body => .ex ((Formula.mem 0 (Fin.last (n + 1))).conjunction body.restrictTo)

private theorem cases_snoc {n : Nat} (first last : D) (v : Fin n → D) :
    Fin.cases (motive := fun _ => D) first (Fin.snoc v last) =
      Fin.snoc (Fin.cases (motive := fun _ => D) first v) last := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, Fin.cases_succ, Fin.snoc_last]
    change last = Fin.snoc (α := fun _ => D) (Fin.cases (motive := fun _ => D) first v) last (Fin.last (n + 1))
    simp only [Fin.snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [Fin.cases_succ, show i.succ.castSucc = i.castSucc.succ from rfl]

theorem Formula.eval_restrictTo (E : D → D → Prop) (bound : D) {n : Nat} (f : Formula n)
    (val : Fin n → {x : D // E x bound}) :
    f.restrictTo.eval E (Fin.snoc (fun i => (val i).val) bound) ↔
      f.eval (fun x y : {x : D // E x bound} => E x.val y.val) val := by
  induction f with
  | mem i k => simp [restrictTo, eval]
  | eq i k => simp [restrictTo, eval, Subtype.ext_iff]
  | bot => rfl
  | imp a b ha hb => simp [restrictTo, eval, ha, hb]
  | ex body ih =>
    simp only [restrictTo, eval, eval_conjunction]
    have values (x : D) (member : E x bound) :
        Fin.cases (motive := fun _ => D) x (Fin.snoc (fun i => (val i).val) bound) =
          Fin.snoc (fun i => (Fin.cases (motive := fun _ => {x : D // E x bound}) ⟨x, member⟩ val i).val) bound := by
      rw [cases_snoc]
      congr 1
      funext i
      cases i using Fin.cases <;> rfl
    have test (x : D) :
        E (Fin.cases x (Fin.snoc (fun i => (val i).val) bound) 0)
          (Fin.cases x (Fin.snoc (fun i => (val i).val) bound) (Fin.last (_ + 1))) ↔ E x bound := by
      rw [cases_snoc]
      simp
    constructor
    · rintro ⟨x, guard, evalBody⟩
      have member := (test x).mp guard
      rw [values x member] at evalBody
      exact ⟨⟨x, member⟩, (ih _).mp evalBody⟩
    · rintro ⟨⟨x, member⟩, evalBody⟩
      refine ⟨x, (test x).mpr member, ?_⟩
      rw [values x member]
      exact (ih _).mpr evalBody


end OpenTuring.FirstOrder.MembershipFragment
