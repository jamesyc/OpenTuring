module
public import I0_387.Source.NativeTheory
public import OpenTuring.SetTheory.GateModel.Collection

/-! Any Foundation-definable relation with parameters can serve as a collection
operand of the native AX instruction. Labels 1 and 2 carry its two arguments. -/
@[expose] public section
namespace I0_387.Source.Collection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NativeSemantics

def parameter (i : Nat) : Nat := 2 * i + 3
def binder (d : Nat) : Nat := 2 * d + 4

def termLabel {n : Nat} (b : Fin n → Nat) : SyntacticSemiterm ℒₛₑₜ n → Nat
  | .bvar i => b i
  | .fvar i => parameter i
  | .func r _ => nomatch r

def compile : {n : Nat} → SetTheorySemiproposition n → (Fin n → Nat) → Nat → Nat
  | _, .verum, _, _ => 0
  | _, .falsum, _, _ => 1
  | _, .rel .eq terms, b, _ => equal (termLabel b (terms 0)) (termLabel b (terms 1))
  | _, .rel .mem terms, b, _ => mem (termLabel b (terms 0)) (termLabel b (terms 1))
  | _, .nrel .eq terms, b, _ => negation (equal (termLabel b (terms 0)) (termLabel b (terms 1)))
  | _, .nrel .mem terms, b, _ => negation (mem (termLabel b (terms 0)) (termLabel b (terms 1)))
  | _, .and p q, b, d => conjunction (compile p b d) (compile q b d)
  | _, .or p q, b, d => imp (negation (compile p b d)) (compile q b d)
  | _, .all p, b, d => all (binder d) (compile p (binder d :> b) (d + 1))
  | _, .exs p, b, d => existential (binder d) (compile p (binder d :> b) (d + 1))

variable {V : Type} [SetStructure V]

local notation "Rel" => (fun (x y : V) => x ∈ y)

private theorem term_read {n : Nat} (b : Fin n → Nat) (s : Nat → V) (t : SyntacticSemiterm ℒₛₑₜ n) :
    s (termLabel b t) = t.val (s ∘ b) (s ∘ parameter) := by
  cases t with
  | bvar _ | fvar _ => rfl
  | func fn _ => exact nomatch fn

private theorem values_read {n : Nat} (b : Fin n → Nat) (s : Nat → V)
    (terms : Fin 2 → SyntacticSemiterm ℒₛₑₜ n) :
    Semiterm.val (s ∘ b) (s ∘ parameter) ∘ terms =
      ![s (termLabel b (terms 0)), s (termLabel b (terms 1))] := by
  rw [Matrix.fun_eq_vec_two (Semiterm.val (s ∘ b) (s ∘ parameter) ∘ terms)]
  simp only [Function.comp_apply, term_read]

private theorem extendBound {n : Nat} (b : Fin n → Nat) (s : Nat → V) {d : Nat}
    (before : ∀ i, b i < binder d) (value : V) :
    (put s (binder d) value ∘ (binder d :> b)) = value :> (s ∘ b) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [put]
  | succ i => simp [put, Function.comp_def, (before i).ne]

private theorem extendFree (s : Nat → V) (d : Nat) (value : V) :
    (put s (binder d) value ∘ parameter) = s ∘ parameter := by
  funext i
  have unequal : parameter i ≠ binder d := by unfold parameter binder; omega
  simp [put, Function.comp_def, unequal]

private theorem raised {n : Nat} (d : Nat) (b : Fin n → Nat) (earlier : ∀ i, b i < binder d)
    (i : Fin (n + 1)) : (binder d :> b) i < binder (d + 1) := by
  cases i using Fin.cases with
  | zero => simp [binder]
  | succ i =>
    have hi := earlier i
    simp [binder] at hi ⊢
    omega

theorem compile_eval (irrefl : ∀ x : V, x ∉ x) {n : Nat} (φ : SetTheorySemiproposition n)
    (b : Fin n → Nat) (d : Nat) (earlier : ∀ i, b i < binder d) (s : Nat → V) :
    Eval Rel s (compile φ b d) ↔ φ.Eval (s ∘ b) (s ∘ parameter) := by
  classical
  induction φ using Semiformula.rec' generalizing d s with
  | hverum => exact ⟨fun _ => trivial, fun _ => eval_zero Rel s⟩
  | hfalsum =>
    change Eval Rel s 1 ↔ False
    exact ⟨refutation_false (E := Rel) irrefl s, False.elim⟩
  | hrel r terms =>
    cases r <;> simp only [compile, eval_mem, eval_equal, Semiformula.eval_rel, values_read] <;> rfl
  | hnrel r terms =>
    cases r <;> simp only [compile, eval_negation (E := Rel) irrefl, eval_mem, eval_equal,
      Semiformula.eval_nrel, values_read] <;> rfl
  | hand p q hp hq =>
    simp [compile, eval_conjunction (E := Rel) irrefl, hp b d earlier s, hq b d earlier s]
  | hor p q hp hq =>
    simp only [compile, eval_imp, eval_negation (E := Rel) irrefl, hp b d earlier s, hq b d earlier s,
      LogicalConnective.HomClass.map_or]
    by_cases left : p.Eval (s ∘ b) (s ∘ parameter) <;> simp [left]
  | hall p ih =>
    simp only [compile, eval_all, Semiformula.eval_all]
    refine forall_congr' fun value => ?_
    rw [ih _ _ (raised d b earlier), extendBound b s earlier value, extendFree s d value]
  | hexs p ih =>
    simp only [compile, eval_existential (E := Rel) irrefl, Semiformula.eval_ex]
    refine exists_congr fun value => ?_
    rw [ih _ _ (raised d b earlier), extendBound b s earlier value, extendFree s d value]

/-- Every relation with set parameters is represented by an operand which
is distinct from the two variable labels used by AX. -/
theorem definable_operand (irrefl : ∀ x : V, x ∉ x) (R : V → V → Prop) (defR : ℒₛₑₜ-relation R)
    (A : V) : ∃ (c : Nat) (s : Nat → V), s 2 = A ∧ 2 < c ∧
      ∀ x y, Eval Rel (put (put s 1 x) 2 y) c ↔ R x y := by
  classical
  obtain ⟨φ, defined⟩ := defR
  let : Inhabited V := ⟨A⟩
  let params := φ.enumerateFVar
  let body : SetTheorySemiproposition 2 := (Rew.rewriteMap φ.idxOfFVar) ▹ φ
  let rel := compile body ![1, 2] 0
  let c := imp (equal 0 0) rel
  let s (i : Nat) : V := if i = 2 then A else params ((i - 3) / 2)
  have above : 2 < c := by
    have bound := OpenTuring.Encoding.Pairing.Cantor.right_le rel 3
    change 2 < 4 * OpenTuring.Encoding.Pairing.Cantor.pair rel 3
    omega
  refine ⟨c, s, by simp [s], above, fun x y => ?_⟩
  let vals := put (put s 1 x) 2 y
  have bounds : (fun i : Fin 2 => vals (![1, 2] i)) = ![x, y] := by
    rw [Matrix.fun_eq_vec_two (fun i : Fin 2 => vals (![1, 2] i))]
    rfl
  have free : vals ∘ parameter = params := by
    funext i
    have one : parameter i ≠ 1 := by unfold parameter; omega
    have two : parameter i ≠ 2 := by unfold parameter; omega
    have step : (parameter i - 3) / 2 = i := by unfold parameter; omega
    simp [vals, s, put, Function.comp_def, one, two, step]
  have guard (i : Fin 2) : (![1, 2] : Fin 2 → Nat) i < binder 0 := by
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;> decide
  change Eval Rel vals c ↔ R x y
  rw [show Eval Rel vals c ↔ Eval Rel vals rel by simp [c, eval_imp, eval_equal]]
  rw [compile_eval irrefl body ![1, 2] 0 guard, free]
  change body.Eval (fun i : Fin 2 => vals (![1, 2] i)) params ↔ _
  rw [bounds]
  simpa [body, params, Semiformula.eval_rewriteMap] using defined.iff ![x, y]

theorem collectionModel {V : Type} [SetStructure V] (irrefl : ∀ x : V, x ∉ x)
    (bundles : ∀ c : Nat, 1 ≠ c → 2 ≠ c → AXSemantics.Valid (fun x y : V => x ∈ y)
      (AX.oldBundle AXSemantics.constructors (AX.factors AXSemantics.constructors 1 2 c))) :
    OpenTuring.GateModel.CollectionModel V := by
  have fixed := bundles 3 (by decide) (by decide)
  refine ⟨AXSemantics.bundle_extensionality irrefl fixed, AXSemantics.bundle_container irrefl fixed, ?_⟩
  intro R defR A
  obtain ⟨c,s,atA,high,reads⟩ := definable_operand irrefl R defR A
  have left : 1 ≠ c := by omega
  have right : 2 ≠ c := by omega
  simpa only [AXSemantics.Reads,atA,reads] using
    AXSemantics.bundle_collection (E := fun x y : V => x ∈ y) irrefl left right (bundles c left right) s

/-- The ordinary ZF model needed by the arithmetic interpretation is the
well-founded part of a model of the native closed axioms. -/
theorem nativeZFMinus {V : Type} [SetStructure V] [Nonempty V] (C : I0_387Native.CalculusConfig)
    [V↓[ℒₛₑₜ] ⊧* NativeTheory.theory C] : OpenTuring.GateModel.ZFWithoutFoundationWithTransitiveSupersets V :=
  (collectionModel (NativeTheory.irrefl (C := C)) fun _ left right =>
    NativeTheory.bundle (C := C) left.symm right.symm).zfMinus

end I0_387.Source.Collection
