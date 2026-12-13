module
public import OpenTuring.Logic.Membership

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Expanded

universe u v
variable {Name : Type u} {V : Type v}

/-- External parameter symbols, independent of the semantic carrier.
Only bound variables participate in binder renaming; `Argument.value` supplies
the interpretation of names explicitly. -/
inductive Argument (Name : Type u) where
  | «variable» (index : Nat)
  | named (name : Name)

def Argument.bound : Argument Name → Nat → Prop
  | .variable i, n => i < n
  | .named _, _ => True

def Argument.value (names : Name → V) : Argument Name → (Nat → V) → V
  | .variable i, s => s i
  | .named x, _ => names x

def Argument.rename (σ : Nat → Nat) : Argument Name → Argument Name
  | .variable i => .variable (σ i)
  | .named p => .named p

inductive Formula (Name : Type u) where
  | bot
  | eq (x y : Argument Name)
  | mem (x y : Argument Name)
  | order (x y : Argument Name)
  | and (left right : Formula Name)
  | or (left right : Formula Name)
  | imp (left right : Formula Name)
  | all (body : Formula Name)
  | ex (body : Formula Name)

def Bound : Formula Name → Nat → Prop
  | .bot, _ => True
  | .eq x y, n | .mem x y, n | .order x y, n => x.bound n ∧ y.bound n
  | .and p q, n | .or p q, n | .imp p q, n => Bound p n ∧ Bound q n
  | .all p, n | .ex p, n => Bound p (n + 1)

def rename (σ : Nat → Nat) : Formula Name → Formula Name
  | .bot => .bot
  | .eq x y => .eq (x.rename σ) (y.rename σ)
  | .mem x y => .mem (x.rename σ) (y.rename σ)
  | .order x y => .order (x.rename σ) (y.rename σ)
  | .and p q => .and (rename σ p) (rename σ q)
  | .or p q => .or (rename σ p) (rename σ q)
  | .imp p q => .imp (rename σ p) (rename σ q)
  | .all p => .all (rename (OpenTuring.Logic.Membership.lift σ) p)
  | .ex p => .ex (rename (OpenTuring.Logic.Membership.lift σ) p)

def eval (E G : V → V → Prop) (names : Name → V) : Formula Name → (Nat → V) → Prop
  | .bot, _ => False
  | .eq x y, s => x.value names s = y.value names s
  | .mem x y, s => E (x.value names s) (y.value names s)
  | .order x y, s => G (x.value names s) (y.value names s)
  | .and p q, s => eval E G names p s ∧ eval E G names q s
  | .or p q, s => eval E G names p s ∨ eval E G names q s
  | .imp p q, s => eval E G names p s → eval E G names q s
  | .all p, s => ∀ x, eval E G names p (pushValue s x)
  | .ex p, s => ∃ x, eval E G names p (pushValue s x)

def neg (p : Formula Name) : Formula Name := .imp p .bot

theorem arg_rename_bound {x : Argument Name} {σ : Nat → Nat} {n m : Nat} (h : x.bound n)
    (under : ∀i, i < n → σ i < m) : (x.rename σ).bound m := by
  cases x with
  | named => trivial
  | «variable» i => exact under i h

theorem rename_bound (p : Formula Name) {σ : Nat → Nat} {n m : Nat} (h : Bound p n)
    (under : ∀ i, i < n → σ i < m) : Bound (rename σ p) m := by
  induction p generalizing σ n m with
  | bot => trivial
  | eq x y | mem x y | order x y => exact ⟨arg_rename_bound h.1 under, arg_rename_bound h.2 under⟩
  | and p q ip iq | or p q ip iq | imp p q ip iq => exact ⟨ip h.1 under, iq h.2 under⟩
  | all p ih | ex p ih =>
    apply ih h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (under i (by omega))

theorem bound_extension {p : Formula Name} {n m : Nat} (hp : Bound p n) (large : n ≤ m) : Bound p m := by
  induction p generalizing n m with
  | bot => trivial
  | eq a b | mem a b | order a b =>
    have monotone (x : Argument Name) (h : x.bound n) : x.bound m := by
      cases x with
      | «variable» i => exact Nat.lt_of_lt_of_le h large
      | named => trivial
    exact ⟨monotone a hp.1,monotone b hp.2⟩
  | and a b ia ib | or a b ia ib | imp a b ia ib => exact ⟨ia hp.1 large,ib hp.2 large⟩
  | all a ih | ex a ih => exact ih hp (Nat.succ_le_succ large)

theorem eval_argument_rename (names : Name → V) (i : Argument Name) (σ : Nat → Nat) (s : Nat → V) :
    (i.rename σ).value names s = i.value names (s ∘ σ) := by
  cases i <;> rfl

theorem eval_rename (E G : V → V → Prop) (names : Name → V) (p : Formula Name) (σ : Nat → Nat) (env : Nat → V) :
    eval E G names (rename σ p) env ↔ eval E G names p (env ∘ σ) := by
  have under (env : Nat → V) (x : V) (σ : Nat → Nat) :
      pushValue env x ∘ OpenTuring.Logic.Membership.lift σ = pushValue (env ∘ σ) x := by
    funext n
    cases n <;> rfl
  induction p generalizing env σ <;> simp only [rename, eval, eval_argument_rename, *]

/-- First-order binary classes allowing arbitrary parameters from the model.
This semantic notion uses the identity valuation; syntax and `eval` also support
a separate name type and any caller-supplied valuation. -/
def Binary (E G : V → V → Prop) (r : V → V → Prop) : Prop :=
  ∃ p : Formula V, Bound p 2 ∧ ∀ env, eval E G id p env ↔ r (env 0) (env 1)

namespace Binary

variable {E G : V → V → Prop} {r s : V → V → Prop}

theorem congr (h : Binary E G r) (eq : ∀ x y, r x y ↔ s x y) : Binary E G s := by
  obtain ⟨p,scope,meaning⟩ := h
  exact ⟨p,scope,fun env => (meaning env).trans (eq _ _)⟩

theorem equality : Binary E G Eq :=
  ⟨.eq (.variable 0) (.variable 1), by simp [Bound, Argument.bound], fun _ => Iff.rfl⟩

theorem membership : Binary E G E :=
  ⟨.mem (.variable 0) (.variable 1), by simp [Bound, Argument.bound], fun _ => Iff.rfl⟩

theorem globalOrder : Binary E G G :=
  ⟨.order (.variable 0) (.variable 1), by simp [Bound, Argument.bound], fun _ => Iff.rfl⟩

theorem universal : Binary E G (fun _ _ => True) :=
  ⟨neg .bot, ⟨trivial,trivial⟩,fun _ => ⟨fun _ => trivial, fun _ h => h⟩⟩

theorem complement (h : Binary E G r) : Binary E G (fun x y => ¬r x y) := by
  obtain ⟨p,scope,meaning⟩ := h
  exact ⟨neg p, ⟨scope,trivial⟩, fun env => not_congr (meaning env)⟩

theorem intersection (h₁ : Binary E G r) (h₂ : Binary E G s) : Binary E G (fun x y => r x y ∧ s x y) := by
  obtain ⟨p,bp,hp⟩ := h₁
  obtain ⟨q,bq,hq⟩ := h₂
  exact ⟨.and p q, ⟨bp,bq⟩, fun env => and_congr (hp env) (hq env)⟩

theorem converse (h : Binary E G r) : Binary E G (fun x y => r y x) := by
  obtain ⟨p,scope,meaning⟩ := h
  let swap (i : Nat) := if i = 0 then 1 else 0
  have bound : ∀ i, i < 2 → swap i < 2 := by intro i _; unfold swap; split <;> omega
  exact ⟨rename swap p, rename_bound p scope bound, fun env =>
    (eval_rename E G id p swap env).trans (meaning (env ∘ swap))⟩

theorem product (hp : Binary E G r) (hq : Binary E G s) :
    Binary E G (fun x y => ∃ z, r x z ∧ s z y) := by
  obtain ⟨p,bp,rp⟩ := hp
  obtain ⟨q,bq,rq⟩ := hq
  let left (i : Nat) := if i = 0 then 1 else 0
  let right (i : Nat) := if i = 0 then 0 else 2
  have boundL : ∀ i, i < 2 → left i < 3 := by intro i _; unfold left; split <;> omega
  have boundR : ∀ i, i < 2 → right i < 3 := by intro i _; unfold right; split <;> omega
  refine ⟨.ex (.and (rename left p) (rename right q)),
    ⟨rename_bound p bp boundL, rename_bound q bq boundR⟩,fun env => ?_⟩
  apply exists_congr
  intro x
  exact and_congr ((eval_rename E G id p left _).trans (rp _)) ((eval_rename E G id q right _).trans (rq _))

theorem column (x : V) : Binary E G (fun y z => y = x ∧ z = x) :=
  ⟨.and (.eq (.variable 0) (.named x)) (.eq (.variable 1) (.named x)),
    by simp [Bound, Argument.bound],fun _ => Iff.rfl⟩

end Binary
end OpenTuring.Logic.FirstOrder.Expanded
