module
public import OpenTuring.Logic.Stratification

/-! The membership language with an explicit set predicate.

This is the core NFU schema: extensionality is restricted to sets, membership
implies sethood of the target, and every stratified formula has a set extension.
Infinity and any Cantorian-set axiom are separate additional assertions.
The existing membership language embeds without changing its semantics or its
stratification judgement.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.Logic.Membership (pushValue)

inductive Formula where
  | bot : Formula
  | set : Nat → Formula
  | mem : Nat → Nat → Formula
  | eq : Nat → Nat → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | all : Formula → Formula
  | ex : Formula → Formula
  deriving DecidableEq, Repr

def Formula.eval {V : Type u} (S : V → Prop) (E : V → V → Prop) :
    Formula → (Nat → V) → Prop
  | .bot, _ => False
  | .set i, env => S (env i)
  | .mem i j, env => E (env i) (env j)
  | .eq i j, env => env i = env j
  | .and p q, env => p.eval S E env ∧ q.eval S E env
  | .or p q, env => p.eval S E env ∨ q.eval S E env
  | .imp p q, env => p.eval S E env → q.eval S E env
  | .all p, env => ∀x, p.eval S E (pushValue env x)
  | .ex p, env => ∃x, p.eval S E (pushValue env x)

/-- The set predicate imposes no constraint on an object's relative type. -/
def StratifiedAt (types : Nat → Int) : Formula → Prop
  | .bot | .set _ => True
  | .mem i j => types i + 1 = types j
  | .eq i j => types i = types j
  | .and p q | .or p q | .imp p q => StratifiedAt types p ∧ StratifiedAt types q
  | .all p | .ex p => ∃t, StratifiedAt (pushValue types t) p

def Stratified (p : Formula) : Prop := ∃types, StratifiedAt types p

def Formula.ofMembership : OpenTuring.Logic.Membership.Formula → Formula
  | .bot => .bot
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .and p q => .and (ofMembership p) (ofMembership q)
  | .or p q => .or (ofMembership p) (ofMembership q)
  | .imp p q => .imp (ofMembership p) (ofMembership q)
  | .all p => .all (ofMembership p)
  | .ex p => .ex (ofMembership p)

theorem Formula.eval_ofMembership {V : Type u} (S : V → Prop) (E : V → V → Prop)
    (p : OpenTuring.Logic.Membership.Formula) (env : Nat → V) :
    (ofMembership p).eval S E env ↔ OpenTuring.Logic.Membership.eval E p env := by
  induction p generalizing env with
  | bot | mem | eq => rfl
  | and p q hp hq => exact and_congr (hp env) (hq env)
  | or p q hp hq => exact or_congr (hp env) (hq env)
  | imp p q hp hq => exact imp_congr (hp env) (hq env)
  | all p ih => exact forall_congr' (fun x => ih (pushValue env x))
  | ex p ih => exact exists_congr (fun x => ih (pushValue env x))

theorem Formula.stratifiedAt_ofMembership (p : OpenTuring.Logic.Membership.Formula)
    (types : Nat → Int) :
    StratifiedAt types (ofMembership p) ↔ NF.StratifiedAt types p := by
  induction p generalizing types with
  | bot | mem | eq => rfl
  | and p q hp hq | or p q hp hq | imp p q hp hq => exact and_congr (hp types) (hq types)
  | all p ih | ex p ih => exact exists_congr (fun t => ih (pushValue types t))

/-- Core NFU model, with no Infinity or choice principle built into the interface. -/
structure SetModel {V : Type u} (S : V → Prop) (E : V → V → Prop) : Prop where
  member_set : ∀{x a}, E x a → S a
  extensional : ∀{a b}, S a → S b → (∀x, E x a ↔ E x b) → a = b
  comprehension : ∀p, Stratified p → ∀env : Nat → V,
    ∃a, S a ∧ ∀x, E x a ↔ p.eval S E (pushValue env x)

/-- A first-order NFU model with an explicitly nonempty carrier. The older
`SetModel` is the raw structural contract: its fields alone allow an empty
carrier, since there is then no assignment for comprehension. -/
structure InhabitedSetModel {V : Type u} (S : V → Prop) (E : V → V → Prop) : Prop
    extends SetModel S E where
  nonempty : Nonempty V

theorem SetModel.withNonempty {V : Type u} {S : V → Prop} {E : V → V → Prop}
    (model : SetModel S E) (inhabited : Nonempty V) : InhabitedSetModel S E :=
  ⟨model, inhabited⟩

/-- The old membership fragment is an exact special case of the NFU schema. -/
theorem SetModel.membership_comprehension {V : Type u} {S : V → Prop} {E : V → V → Prop}
    (model : SetModel S E) (p : OpenTuring.Logic.Membership.Formula)
    (stratified : NF.Stratified p) (env : Nat → V) :
    ∃a, S a ∧ ∀x, E x a ↔ OpenTuring.Logic.Membership.eval E p (pushValue env x) := by
  obtain ⟨types,typed⟩ := stratified
  obtain ⟨a,setA,correct⟩ := model.comprehension (Formula.ofMembership p)
    ⟨types,(Formula.stratifiedAt_ofMembership p types).mpr typed⟩ env
  exact ⟨a,setA,fun x => (correct x).trans (Formula.eval_ofMembership S E p _)⟩

end OpenTuring.Theory.NFU
