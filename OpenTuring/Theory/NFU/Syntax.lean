module
public import OpenTuring.Theory.NFU.Semantics

/-! Scope and variable operations for NFU's existing set-predicate language.
This layer is independent of Infinity, choice, and Cantorian sets. The
first-order proof backend is provided separately. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open OpenTuring.Logic.Membership (pushValue lift)

def Formula.Bound : Formula → Nat → Prop
  | .bot,_ => True
  | .set i,n => i < n
  | .mem i j,n | .eq i j,n => i < n ∧ j < n
  | .and p q,n | .or p q,n | .imp p q,n => p.Bound n ∧ q.Bound n
  | .all p,n | .ex p,n => p.Bound (n+1)

abbrev Formula.Closed (p : Formula) : Prop := p.Bound 0

theorem Formula.Bound.mono {p : Formula} {n m : Nat} (scope : p.Bound n) (larger : n ≤ m) :
    p.Bound m := by
  induction p generalizing n m with
  | bot => trivial
  | set i => exact Nat.lt_of_lt_of_le scope larger
  | mem i j | eq i j => exact ⟨Nat.lt_of_lt_of_le scope.1 larger,Nat.lt_of_lt_of_le scope.2 larger⟩
  | and p q hp hq | or p q hp hq | imp p q hp hq => exact ⟨hp scope.1 larger,hq scope.2 larger⟩
  | all p ih | ex p ih => exact ih scope (Nat.succ_le_succ larger)

theorem Formula.bounded (p : Formula) : ∃n, p.Bound n := by
  induction p with
  | bot => exact ⟨0,trivial⟩
  | set i => exact ⟨i+1,Nat.lt_succ_self i⟩
  | mem i j | eq i j => exact ⟨max i j+1,by simp only [Bound]; omega⟩
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨m,hm⟩ := hq
    exact ⟨max n m,hn.mono (Nat.le_max_left _ _),hm.mono (Nat.le_max_right _ _)⟩
  | all p ih | ex p ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,hn.mono (Nat.le_succ n)⟩

def Formula.rename (map : Nat → Nat) : Formula → Formula
  | .bot => .bot
  | .set i => .set (map i)
  | .mem i j => .mem (map i) (map j)
  | .eq i j => .eq (map i) (map j)
  | .and p q => .and (p.rename map) (q.rename map)
  | .or p q => .or (p.rename map) (q.rename map)
  | .imp p q => .imp (p.rename map) (q.rename map)
  | .all p => .all (p.rename (lift map))
  | .ex p => .ex (p.rename (lift map))

theorem Formula.rename_bound (p : Formula) {n m : Nat} (scope : p.Bound n)
    (map : Nat → Nat) (within : ∀i, i < n → map i < m) : (p.rename map).Bound m := by
  induction p generalizing map n m with
  | bot => trivial
  | set i => exact within i scope
  | mem i j | eq i j => exact ⟨within i scope.1,within j scope.2⟩
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    exact ⟨hp scope.1 map within,hq scope.2 map within⟩
  | all p ih | ex p ih =>
    apply ih scope
    intro i bounded
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (within i (by omega))

theorem Formula.eval_rename {V : Type u} (S : V → Prop) (E : V → V → Prop)
    (p : Formula) (map : Nat → Nat) (env : Nat → V) :
    (p.rename map).eval S E env ↔ p.eval S E (env ∘ map) := by
  have lifted (env : Nat → V) (map : Nat → Nat) (x : V) :
      pushValue env x ∘ lift map = pushValue (env ∘ map) x := by
    funext i
    cases i <;> rfl
  induction p generalizing map env with
  | bot | set | mem | eq => rfl
  | and p q hp hq => exact and_congr (hp map env) (hq map env)
  | or p q hp hq => exact or_congr (hp map env) (hq map env)
  | imp p q hp hq => exact imp_congr (hp map env) (hq map env)
  | all p ih =>
    exact forall_congr' fun x => (ih (lift map) (pushValue env x)).trans (by rw [lifted])
  | ex p ih =>
    exact exists_congr fun x => (ih (lift map) (pushValue env x)).trans (by rw [lifted])

theorem Formula.eval_congr {V : Type u} {S : V → Prop} {E : V → V → Prop}
    {p : Formula} {n : Nat} (scope : p.Bound n) {env other : Nat → V}
    (same : ∀i, i < n → env i = other i) : p.eval S E env ↔ p.eval S E other := by
  induction p generalizing n env other with
  | bot => rfl
  | set i => simp only [eval,same i scope]
  | mem i j | eq i j => simp only [eval,same i scope.1,same j scope.2]
  | and p q hp hq => exact and_congr (hp scope.1 same) (hq scope.2 same)
  | or p q hp hq => exact or_congr (hp scope.1 same) (hq scope.2 same)
  | imp p q hp hq => exact imp_congr (hp scope.1 same) (hq scope.2 same)
  | all p ih =>
    apply forall_congr'
    intro x
    apply ih scope
    intro i bounded
    cases i with
    | zero => rfl
    | succ i => exact same i (by omega)
  | ex p ih =>
    apply exists_congr
    intro x
    apply ih scope
    intro i bounded
    cases i with
    | zero => rfl
    | succ i => exact same i (by omega)

def Formula.allPrefix : Nat → Formula → Formula
  | 0,p => p
  | n+1,p => .all (allPrefix n p)

theorem Formula.allPrefix_bound {p : Formula} {n m : Nat} (scope : p.Bound (n+m)) :
    (p.allPrefix n).Bound m := by
  induction n generalizing m with
  | zero => simpa only [allPrefix,Nat.zero_add] using scope
  | succ n ih => exact ih (m := m+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using scope)

theorem Formula.eval_allPrefix {V : Type u} {S : V → Prop} {E : V → V → Prop}
    {p : Formula} (valid : ∀env, p.eval S E env) (n : Nat) (env : Nat → V) :
    (p.allPrefix n).eval S E env := by
  induction n generalizing env with
  | zero => exact valid env
  | succ n ih => exact fun x => ih (pushValue env x)

theorem Formula.allPrefix_elim {V : Type u} {S : V → Prop} {E : V → V → Prop}
    {p : Formula} (n : Nat) (valid : ∀env, (p.allPrefix n).eval S E env) (env : Nat → V) :
    p.eval S E env := by
  induction n with
  | zero => exact valid env
  | succ n ih =>
    apply ih
    intro values
    have split : pushValue (fun i => values (i+1)) (values 0) = values := by
      funext i
      cases i <;> rfl
    simpa only [split] using valid (fun i => values (i+1)) (values 0)

theorem Formula.bound_ofMembership (p : OpenTuring.Logic.Membership.Formula) (n : Nat) :
    (Formula.ofMembership p).Bound n ↔ OpenTuring.Logic.Membership.Bound p n := by
  induction p generalizing n with
  | bot | mem | eq => rfl
  | and p q hp hq | or p q hp hq | imp p q hp hq => exact and_congr (hp n) (hq n)
  | all p ih | ex p ih => exact ih (n+1)

end OpenTuring.Theory.NFU
