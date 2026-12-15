module
public import OpenTuring.Calculus.BinaryImplication
public import OpenTuring.Encoding.Postfix

/-! The seven literal postfix rows supplied with the target machine.

This file defines and checks the numerical source calculus. Its guard is
positive cache for every row and positive rank for the final row. Establishing
that these are exactly the rows observed by the literal machine is a separate
machine-simulation obligation. `RelationLaws` exposes the semantic obligations;
it does not identify them with NF or the axiom of Cantorian sets.
-/
@[expose] public section

namespace NFCS149.Calculus

open OpenTuring.Search.CounterExpressions
open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Calculus.Detachment
open OpenTuring.Encoding.Postfix

abbrev Expr := CounterExpr 3
abbrev I := OpenTuring.Calculus.BinaryImplication.atom
abbrev E := OpenTuring.Calculus.BinaryImplication.imp

def H (x : Nat) := E 0 x

inductive Row where
  | konst | tester | extensional | congruence | composition | transitivity | cantorian
  deriving DecidableEq, Repr

def rowOrder : List Row :=
  [.konst, .tester, .extensional, .congruence, .composition, .transitivity, .cantorian]

def word : Row → String
  | .konst => "ZZC*+*A*C*"
  | .tester => "BC*ZC*+B*A*A**+"
  | .extensional => "ZCCB*+**+BCB*+**AB**ZC*+B*AC***"
  | .congruence => "AB*AC*BC***+"
  | .composition => "Z+B*A*C*BZC*+*AC***"
  | .transitivity => "AB*AC*BC**+*+"
  | .cantorian => "ZAAA*+Z***+AZAAZAAA*+Z***+*A*Z***+**AC**AA*+ZC*+**"

def rankExpr : Expr := .input 0
def parameterExpr : Expr := .input 1
def cacheExpr : Expr := .input 2
def zeroExpr : Expr := .number 0
def successorExpr (x : Expr) : Expr := .add x (.number 1)
def atomExpr (x y : Expr) : Expr := .tagged 2 0 x y
def impExpr (x y : Expr) : Expr := successorExpr (atomExpr x y)
def headerExpr (x : Expr) : Expr := impExpr zeroExpr x

def csDiagonalExpr (a : Expr) : Expr := impExpr a a
def csFirstExpr (a : Expr) : Expr :=
  headerExpr (atomExpr a (atomExpr (csDiagonalExpr a) zeroExpr))
def csSecondExpr (a : Expr) : Expr :=
  headerExpr (atomExpr a
    (atomExpr (atomExpr (atomExpr a (csFirstExpr a)) a) zeroExpr))

/-- Each expression records one literal row, before assigning its three inputs. -/
def expression (row : Row) : Expr :=
  let a := rankExpr
  let b := parameterExpr
  let c := cacheExpr
  match row with
  | .konst => atomExpr (atomExpr (atomExpr zeroExpr (headerExpr c)) a) c
  | .tester => impExpr (atomExpr b c)
      (atomExpr (atomExpr (atomExpr (headerExpr c) b) a) a)
  | .extensional =>
      let w := impExpr c b
      let d := atomExpr (headerExpr (atomExpr c w)) (atomExpr b w)
      atomExpr (atomExpr d (atomExpr a b)) (atomExpr (atomExpr (headerExpr c) b) (atomExpr a c))
  | .congruence => impExpr (atomExpr a b) (atomExpr (atomExpr a c) (atomExpr b c))
  | .composition => atomExpr
      (atomExpr (atomExpr (atomExpr (successorExpr zeroExpr) b) a) c)
      (atomExpr (atomExpr b (headerExpr c)) (atomExpr a c))
  | .transitivity => impExpr (atomExpr a b) (impExpr (atomExpr a c) (atomExpr b c))
  | .cantorian => atomExpr
      (atomExpr (atomExpr (csFirstExpr a) (atomExpr a (csSecondExpr a))) (atomExpr a c))
      (atomExpr (csDiagonalExpr a) (headerExpr c))

abbrev Letter := Token Expr Unit Unit

def letter? : Char → Option Letter
  | 'A' => some (.value rankExpr)
  | 'B' => some (.value parameterExpr)
  | 'C' => some (.value cacheExpr)
  | 'Z' => some (.value zeroExpr)
  | '+' => some (.unary ())
  | '*' => some (.binary ())
  | _ => none

def letters? (row : Row) : Option (List Letter) := (word row).toList.mapM letter?

def evaluate? (row : Row) : Option (List Expr) :=
  (letters? row).bind (fun ops =>
    run (fun _ => successorExpr) (fun _ => atomExpr) ops [])

/-- A kernel computation checks all 150 characters, including underflow and
the requirement that every row has exactly one final expression. -/
theorem literal_rows (row : Row) : evaluate? row = some [expression row] := by
  cases row <;> decide

/-- A row can run above an arbitrary saved stack without touching it. -/
theorem literal_framed (row : Row) (tail : List Expr) :
    (letters? row).bind (fun ops =>
      run (fun _ => successorExpr) (fun _ => atomExpr) ops tail) =
      some (expression row :: tail) := by
  have computation := literal_rows row
  cases hp : letters? row with
  | none => simp [evaluate?, hp] at computation
  | some ops =>
    simp only [evaluate?, hp, Option.bind_some] at computation
    simp only [Option.bind_some]
    simpa only [List.nil_append, List.cons_append] using
      run_frame (fun _ => successorExpr) (fun _ => atomExpr) ops computation tail

theorem literal_character_count :
    (rowOrder.map (fun row => (word row).length)).foldl Nat.add 0 = 150 := by decide

def inputs (a b c : Nat) (i : Fin 3) : Nat :=
  if i = 0 then a else if i = 1 then b else c

def value (row : Row) (a b c : Nat) : Nat := (expression row).eval (inputs a b c)

@[simp] theorem eval_atomExpr (env : Fin 3 → Nat) (x y : Expr) :
    (atomExpr x y).eval env = I (x.eval env) (y.eval env) := rfl

@[simp] theorem eval_impExpr (env : Fin 3 → Nat) (x y : Expr) :
    (impExpr x y).eval env = E (x.eval env) (y.eval env) := by
  simp [impExpr, successorExpr, atomExpr, CounterExpr.eval, E, imp, taggedNat]

@[simp] theorem eval_headerExpr (env : Fin 3 → Nat) (x : Expr) :
    (headerExpr x).eval env = H (x.eval env) := by
  simp only [headerExpr, eval_impExpr, zeroExpr, CounterExpr.eval, H]

def csDiagonal (a : Nat) := E a a
def csFirst (a : Nat) := H (I a (I (csDiagonal a) 0))
def csSecond (a : Nat) := H (I a (I (I (I a (csFirst a)) a) 0))

def csLeft (a c : Nat) := I (I (csFirst a) (I a (csSecond a))) (I a c)
def csRight (a c : Nat) := I (csDiagonal a) (H c)

@[simp] theorem value_konst (a b c : Nat) :
    value .konst a b c = I (I (I 0 (H c)) a) c := by
  simp [value, expression, rankExpr, cacheExpr, zeroExpr, inputs, CounterExpr.eval]

@[simp] theorem value_tester (a b c : Nat) :
    value .tester a b c = E (I b c) (I (I (I (H c) b) a) a) := by
  simp [value, expression, rankExpr, parameterExpr, cacheExpr, inputs, CounterExpr.eval]

@[simp] theorem value_extensional (a b c : Nat) :
    value .extensional a b c =
      I (I (I (H (I c (E c b))) (I b (E c b))) (I a b))
        (I (I (H c) b) (I a c)) := by
  simp [value, expression, rankExpr, parameterExpr, cacheExpr, inputs, CounterExpr.eval]

@[simp] theorem value_congruence (a b c : Nat) :
    value .congruence a b c = E (I a b) (I (I a c) (I b c)) := by
  simp [value, expression, rankExpr, parameterExpr, cacheExpr, inputs, CounterExpr.eval]

@[simp] theorem value_composition (a b c : Nat) :
    value .composition a b c = I (I (I (I 1 b) a) c) (I (I b (H c)) (I a c)) := by
  simp [value, expression, rankExpr, parameterExpr, cacheExpr, successorExpr, zeroExpr,
    inputs, CounterExpr.eval]

@[simp] theorem value_transitivity (a b c : Nat) :
    value .transitivity a b c = E (I a b) (E (I a c) (I b c)) := by
  simp [value, expression, rankExpr, parameterExpr, cacheExpr, inputs, CounterExpr.eval]

@[simp] theorem value_cantorian (a b c : Nat) :
    value .cantorian a b c = I (csLeft a c) (csRight a c) := by
  simp [value, expression, rankExpr, cacheExpr, csDiagonalExpr, csFirstExpr, csSecondExpr,
    csLeft, csRight, csDiagonal, csFirst, csSecond, zeroExpr, inputs, CounterExpr.eval]

/-- The final row strictly exceeds its cache argument, for every rank. -/
theorem cantorian_above_cache (a b c : Nat) : c < value .cantorian a b c := by
  rw [value_cantorian]
  have hh : c < H c := imp_right_lt 0 c
  have hr : H c ≤ csRight a c := atom_right_le (csDiagonal a) (H c)
  have hv : csRight a c ≤ I (csLeft a c) (csRight a c) := atom_right_le _ _
  omega

/-- In the NF132 comparison discipline, the automatic comparison after the
last rank-zero row therefore misses. This is an arithmetic fact, not a proof
that the target tape implements that discipline. -/
theorem last_row_comparison_misses (b c : Nat) : c ≠ E (value .cantorian 0 b c) b := by
  have hc := cantorian_above_cache 0 b c
  have hi : value .cantorian 0 b c < E (value .cantorian 0 b c) b := imp_left_lt _ _
  omega

/-- Interpreting the symbolic postfix evaluation commutes with every assignment. -/
theorem literal_substitution (row : Row) (env : Fin 3 → Nat) :
    (letters? row).bind (fun ops =>
      run (fun _ x => x + 1) (fun _ => I)
        (ops.map (Token.map (CounterExpr.eval env))) []) =
      some [(expression row).eval env] := by
  have computation := literal_rows row
  cases hp : letters? row with
  | none => simp [evaluate?, hp] at computation
  | some ops =>
    simp only [evaluate?, hp, Option.bind_some] at computation
    simp only [Option.bind_some]
    have hm := run_map (CounterExpr.eval env)
      (fun _ : Unit => successorExpr) (fun _ : Unit => atomExpr)
      (fun _ : Unit => fun x : Nat => x + 1) (fun _ : Unit => I)
      (fun _ _ => rfl) (fun _ _ _ => rfl) ops []
    simpa only [List.map_nil, computation, Option.map_some, List.map_cons] using hm

def Admissible (row : Row) (a c : Nat) : Prop :=
  0 < c ∧ (row = .cantorian → 0 < a)

inductive Basis : Nat → Prop where
  | zero : Basis 0
  | row (r : Row) (a b c : Nat) : Admissible r a c → Basis (value r a b c)

abbrev Generated := Derived E Basis

theorem generated_zero : Generated 0 := .base .zero
theorem generated_row (row : Row) (a b c : Nat) (h : Admissible row a c) :
    Generated (value row a b c) := .base (.row row a b c h)
theorem generated_mp {a b : Nat} : Generated (E a b) → Generated a → Generated b := .mp

/-- The relation extracted from numerical derivations. -/
def Rel (x y : Nat) : Prop := Generated (I x y)

theorem rel_konst (a : Nat) {c : Nat} (hc : 0 < c) : Rel (I (I 0 (H c)) a) c := by
  have h := generated_row .konst a 0 c ⟨hc, by intro h; cases h⟩
  simpa only [value_konst, Rel] using h

theorem rel_fork {a b c : Nat} (hc : 0 < c) (hab : Rel a b) (hac : Rel a c) : Rel b c := by
  have h := generated_row .transitivity a b c ⟨hc, by intro h; cases h⟩
  rw [value_transitivity] at h
  exact generated_mp (generated_mp h hab) hac

theorem rel_refl (x : Nat) : Rel x x := by
  by_cases hx : x = 0
  · subst x
    exact generated_zero
  · have positive : 0 < x := Nat.pos_of_ne_zero hx
    exact rel_fork positive (rel_konst 0 positive) (rel_konst 0 positive)

theorem rel_symm {x y : Nat} (hx : 0 < x) (hxy : Rel x y) : Rel y x :=
  rel_fork hx hxy (rel_refl x)

theorem rel_trans {x y z : Nat} (hx : 0 < x) (hz : 0 < z)
    (hxy : Rel x y) (hyz : Rel y z) : Rel x z :=
  rel_fork hz (rel_symm hx hxy) hyz

theorem rel_apply {x y z : Nat} (hz : 0 < z) (hxy : Rel x y) : Rel (I x z) (I y z) := by
  have h := generated_row .congruence x y z ⟨hz, by intro h; cases h⟩
  rw [value_congruence] at h
  exact generated_mp h hxy

/-- The extracted relation is an equivalence on positive codes. -/
def positiveSetoid : Setoid {n : Nat // 0 < n} where
  r x y := Rel x.val y.val
  iseqv := ⟨fun x => rel_refl x.val,
    fun {x} {_} h => rel_symm x.property h,
    fun {x} {_} {z} h k => rel_trans x.property z.property h k⟩

/-- These are literal numerical equations. Deriving them from the actual
membership theory NF+CS, and the converse interpretation, are separate work. -/
structure RelationLaws (R : Nat → Nat → Prop) : Prop where
  seed : R 0 0
  konst : ∀ a c, 0 < c → R (I (I 0 (H c)) a) c
  tester : ∀ a b c, 0 < c → R b c → R (I (I (H c) b) a) a
  extensional : ∀ a b c, 0 < c →
    R (I (I (H (I c (E c b))) (I b (E c b))) (I a b))
      (I (I (H c) b) (I a c))
  congruence : ∀ a b c, 0 < c → R a b → R (I a c) (I b c)
  composition : ∀ a b c, 0 < c → R (I (I (I 1 b) a) c) (I (I b (H c)) (I a c))
  transitivity : ∀ a b c, 0 < c → R a b → R a c → R b c
  cantorian : ∀ a c, 0 < c → 0 < a → R (csLeft a c) (csRight a c)

private theorem tester_consequent_large (a b c : Nat) :
    1 < I (I (I (H c) b) a) a := by
  have hp : 0 < H c := imp_pos 0 c
  have h₁ : 2 ≤ I (H c) b := atom_ge_two_of_left_pos b hp
  have h₂ : 2 ≤ I (I (H c) b) a := atom_ge_two_of_left_pos a (show 0 < I (H c) b by omega)
  have h₃ : 2 ≤ I (I (I (H c) b) a) a := atom_ge_two_of_left_pos a (show 0 < I (I (H c) b) a by omega)
  omega

private theorem congruence_consequent_large (a b : Nat) {c : Nat} (hc : 0 < c) :
    1 < I (I a c) (I b c) := by
  have h₁ : 2 ≤ I a c := atom_ge_two_of_right_pos a hc
  have h₂ : 2 ≤ I (I a c) (I b c) := atom_ge_two_of_left_pos (I b c) (show 0 < I a c by omega)
  omega

theorem row_sound {R : Nat → Nat → Prop} (laws : RelationLaws R)
    (row : Row) (a b c : Nat) (h : Admissible row a c) : Holds R (value row a b c) := by
  rcases h with ⟨hc, ha⟩
  cases row with
  | konst => simpa only [value_konst, holds_atom] using laws.konst a c hc
  | tester =>
    simp only [value_tester, holds_imp, holds_atom]
    exact ⟨tester_consequent_large a b c, laws.tester a b c hc⟩
  | extensional =>
    simpa only [value_extensional, holds_atom] using laws.extensional a b c hc
  | congruence =>
    simp only [value_congruence, holds_imp, holds_atom]
    exact ⟨congruence_consequent_large a b hc, laws.congruence a b c hc⟩
  | composition =>
    simpa only [value_composition, holds_atom] using laws.composition a b c hc
  | transitivity =>
    simp only [value_transitivity, holds_imp, holds_atom]
    have hbc : 1 < I b c := atom_ge_two_of_right_pos b hc
    have hie : I b c < E (I a c) (I b c) := imp_right_lt _ _
    exact ⟨by omega, fun hab => ⟨hbc, laws.transitivity a b c hc hab⟩⟩
  | cantorian =>
    simpa only [value_cantorian, holds_atom] using laws.cantorian a c hc (ha rfl)

theorem generated_sound {R : Nat → Nat → Prop} (laws : RelationLaws R)
    {n : Nat} (proof : Generated n) : Holds R n := by
  apply proof.sound ?_ (fun p q => holds_mp p q)
  intro n h
  cases h with
  | zero =>
    change Holds R (I 0 0)
    exact (holds_atom R 0 0).mpr laws.seed
  | row row a b c h => exact row_sound laws row a b c h

theorem generated_ne_two {R : Nat → Nat → Prop} (laws : RelationLaws R)
    (separate : ¬R 0 1) : ¬Generated 2 := by
  intro proof
  have h := generated_sound laws proof
  change Holds R (I 0 1) at h
  exact separate ((holds_atom R 0 1).mp h)

theorem universalRelationLaws : RelationLaws (fun _ _ => True) where
  seed := trivial
  konst := by intros; trivial
  tester := by intros; trivial
  extensional := by intros; trivial
  congruence := by intros; trivial
  composition := by intros; trivial
  transitivity := by intros; trivial
  cantorian := by intros; trivial

theorem generated_ne_one : ¬Generated 1 :=
  fun proof => not_holds_one _ (generated_sound universalRelationLaws proof)

theorem generated_ne_three : ¬Generated 3 :=
  fun proof => not_holds_three _ (generated_sound universalRelationLaws proof)

theorem row_shape (row : Row) (a b c : Nat) : Shape (value row a b c) := by
  cases row with
  | konst => rw [value_konst]; exact .atom _ _
  | tester => rw [value_tester]; exact .imp _ _ (.atom _ _)
  | extensional => rw [value_extensional]; exact .atom _ _
  | congruence => rw [value_congruence]; exact .imp _ _ (.atom _ _)
  | composition => rw [value_composition]; exact .atom _ _
  | transitivity => rw [value_transitivity]; exact .imp _ _ (.imp _ _ (.atom _ _))
  | cantorian => rw [value_cantorian]; exact .atom _ _

theorem generated_shape {n : Nat} (proof : Generated n) : Shape n := by
  apply proof.sound ?_ (fun p _ => p.imp_inv.2)
  intro n h
  cases h with
  | zero => exact .atom 0 0
  | row row a b c _ => exact row_shape row a b c

abbrev Safe := OpenTuring.Calculus.Detachment.Safe E 0 Generated

private theorem header_not_even (x : Nat) : ¬ (E 0 x) % 2 = 0 := by
  rw [imp_mod]
  decide

theorem safe_even_generated {n : Nat} (safe : Safe n) (even : n % 2 = 0) : Generated n :=
  safe.proved_of_atomic (atomic := fun n => n % 2 = 0) header_not_even even

theorem safe_mp {a b : Nat} (conditional : Safe (E a b)) (antecedent : Safe a) : Safe b :=
  OpenTuring.Calculus.Detachment.Safe.mp (atomic := fun n => n % 2 = 0) imp_eq
    header_not_even
    (fun h => (generated_shape h).imp_inv.1)
    (fun p q => generated_mp p q) conditional antecedent

/-- The alarm value is even, so administrative headers cannot create a new hit. -/
theorem safe_two_iff : Safe 2 ↔ Generated 2 :=
  ⟨fun h => safe_even_generated h rfl, fun h => .proof h⟩

/-- Odd administrative values must not be used as contradiction detectors. -/
theorem safe_one : Safe 1 := .header (.proof generated_zero)
theorem safe_three : Safe 3 := .header safe_one

end NFCS149.Calculus
