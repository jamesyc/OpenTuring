module
public import OpenTuring.Arithmetic.SigmaSyntax
public import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy

@[expose] public section
open OpenTuring.Arithmetic.Syntax

namespace OpenTuring.Logic.FirstOrder

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Translate a term after removing the first `k` binder positions. -/
def shiftedTerm {n : Nat} (k : Nat) : ArithmeticSemiterm Empty n → ArithTerm
  | .bvar i => .var (i.val-k)
  | .fvar i => i.elim
  | .func .zero _ => .zero
  | .func .one _ => .one
  | .func .add v => .add (shiftedTerm k (v 0)) (shiftedTerm k (v 1))
  | .func .mul v => .mul (shiftedTerm k (v 0)) (shiftedTerm k (v 1))

def ofFoundationTerm {n : Nat} (t : ArithmeticSemiterm Empty n) : ArithTerm :=
  shiftedTerm 0 t

private theorem shiftedTerm_bShift {n : Nat} (k : Nat) (t : ArithmeticSemiterm Empty n) :
    shiftedTerm (k+1) (Rew.bShift t) = shiftedTerm k t := by
  induction t with
  | bvar i => simp [shiftedTerm]
  | fvar i => exact i.elim
  | func op v ih =>
    cases op <;> simp [Rew.func,shiftedTerm,ih]

/-- Internal structural recursion. Unsupported input uses a sentinel.
Use `compileSigma`, which requires the Σ₁ syntax witness. -/
def SigmaCompiler.Internal.compileUnchecked : {n : Nat} → ArithmeticSemisentence n → SigmaFormula
  | _, .verum => .atom .zero .zero true true
  | _, .falsum => .atom .zero .zero true false
  | _, .rel .eq v => .atom (ofFoundationTerm (v 0)) (ofFoundationTerm (v 1)) true true
  | _, .rel .lt v => .atom (ofFoundationTerm (v 0)) (ofFoundationTerm (v 1)) false true
  | _, .nrel .eq v => .atom (ofFoundationTerm (v 0)) (ofFoundationTerm (v 1)) true false
  | _, .nrel .lt v => .atom (ofFoundationTerm (v 0)) (ofFoundationTerm (v 1)) false false
  | _, .and p q => .conj (SigmaCompiler.Internal.compileUnchecked p) (SigmaCompiler.Internal.compileUnchecked q)
  | _, .or p q => .disj (SigmaCompiler.Internal.compileUnchecked p) (SigmaCompiler.Internal.compileUnchecked q)
  | _, .exs p => .exists_ (SigmaCompiler.Internal.compileUnchecked p)
  | _, .all (.or (.nrel .lt v) p) => .forallLt (shiftedTerm 1 (v 1)) (SigmaCompiler.Internal.compileUnchecked p)
  | _, .all _ => .atom .zero .zero true false

theorem ofFoundationTerm_bound {n : Nat} (t : ArithmeticSemiterm Empty n) :
    (ofFoundationTerm t).bound n := by
  induction t with
  | bvar i => exact i.isLt
  | fvar i => exact i.elim
  | func op v ih =>
    cases op
    · trivial
    · trivial
    · exact ⟨ih 0,ih 1⟩
    · exact ⟨ih 0,ih 1⟩

theorem ofFoundationTerm_eval {n : Nat} (t : ArithmeticSemiterm Empty n)
    {M : Type} [ORingStructure M] (env : Nat → M) :
    Semiterm.valb (fun i => env i.val) t = (ofFoundationTerm t).value env := by
  induction t with
  | bvar i => rfl
  | fvar i => exact i.elim
  | func op v ih =>
    cases op
    · rfl
    · rfl
    · exact congrArg₂ (· + ·) (ih 0) (ih 1)
    · exact congrArg₂ (· * ·) (ih 0) (ih 1)

private def SigmaRepresentation (n : Nat) (φ : ArithmeticSemisentence n) : Prop :=
  (SigmaCompiler.Internal.compileUnchecked φ).bound n ∧ ∀ (M : Type) [ORingStructure M] (env : Nat → M),
    φ.Evalb (fun i => env i.val) ↔ (SigmaCompiler.Internal.compileUnchecked φ).value env

private theorem representsAtomic {n : Nat} (a b : ArithmeticSemiterm Empty n) (eq pos : Bool) :
    SigmaRepresentation n
      (if eq then if pos then .rel Language.ORing.Rel.eq ![a,b] else .nrel Language.ORing.Rel.eq ![a,b]
       else if pos then .rel Language.ORing.Rel.lt ![a,b] else .nrel Language.ORing.Rel.lt ![a,b]) := by
  cases eq <;> cases pos <;> refine ⟨⟨ofFoundationTerm_bound a,ofFoundationTerm_bound b⟩,?_⟩ <;>
    intro M _ env
  · change (¬Semiterm.valb (fun i => env i.val) a < Semiterm.valb (fun i => env i.val) b) ↔ _
    rw [ofFoundationTerm_eval,ofFoundationTerm_eval]
    rfl
  · change (Semiterm.valb (fun i => env i.val) a < Semiterm.valb (fun i => env i.val) b) ↔ _
    rw [ofFoundationTerm_eval,ofFoundationTerm_eval]
    rfl
  · change (Semiterm.valb (fun i => env i.val) a ≠ Semiterm.valb (fun i => env i.val) b) ↔ _
    rw [ofFoundationTerm_eval,ofFoundationTerm_eval]
    rfl
  · change (Semiterm.valb (fun i => env i.val) a = Semiterm.valb (fun i => env i.val) b) ↔ _
    rw [ofFoundationTerm_eval,ofFoundationTerm_eval]
    rfl

private theorem SigmaCompiler.Internal.compileUnchecked_correct {n : Nat} (φ : ArithmeticSemisentence n)
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    (SigmaCompiler.Internal.compileUnchecked φ).bound n ∧ ∀ (M : Type) [ORingStructure M] (env : Nat → M),
      φ.Evalb (fun i => env i.val) ↔ (SigmaCompiler.Internal.compileUnchecked φ).value env := by
  change SigmaRepresentation n φ
  apply Bounding.Hierarchy.arithmetic_sigma₁_induction' h (P := SigmaRepresentation)
  case hVerum =>
    intro m
    exact ⟨⟨trivial,trivial⟩,fun _ _ _ =>
      ⟨fun _ => rfl,fun _ => trivial⟩⟩
  case hFalsum =>
    intro m
    exact ⟨⟨trivial,trivial⟩,fun _ _ _ =>
      ⟨False.elim,fun h => h rfl⟩⟩
  case hEQ =>
    intro n a b
    exact representsAtomic a b true true
  case hNEQ =>
    intro n a b
    exact representsAtomic a b true false
  case hLT =>
    intro n a b
    exact representsAtomic a b false true
  case hNLT =>
    intro n a b
    exact representsAtomic a b false false
  case hAnd =>
    intro n p q _ _ ip iq

    obtain ⟨ha,ea⟩ := ip
    obtain ⟨hb,eb⟩ := iq
    exact ⟨⟨ha,hb⟩,fun M _ env => and_congr (ea M env) (eb M env)⟩
  case hOr =>
    intro n p q _ _ ip iq

    obtain ⟨ha,ea⟩ := ip
    obtain ⟨hb,eb⟩ := iq
    exact ⟨⟨ha,hb⟩,fun M _ env => or_congr (ea M env) (eb M env)⟩
  case hBall =>
    intro n t p _ ih

    obtain ⟨ha,meaning⟩ := ih
    have compiles : SigmaCompiler.Internal.compileUnchecked (Semiformula.ballLT t p) =
        .forallLt (ofFoundationTerm t) (SigmaCompiler.Internal.compileUnchecked p) := by
      change SigmaFormula.forallLt (shiftedTerm 1 (Rew.bShift t)) (SigmaCompiler.Internal.compileUnchecked p) = _
      rw [shiftedTerm_bShift]
      rfl
    change (SigmaCompiler.Internal.compileUnchecked (Semiformula.ballLT t p)).bound n ∧
      ∀ (M : Type) [ORingStructure M] (env : Nat → M),
        (Semiformula.ballLT t p).Evalb (fun i => env i.val) ↔
          (SigmaCompiler.Internal.compileUnchecked (Semiformula.ballLT t p)).value env
    rw [compiles]
    refine ⟨⟨ofFoundationTerm_bound t,ha⟩,fun M _ env => ?_⟩
    have extend (x : M) :
        (fun i : Fin (n+1) => (fun | 0 => x | k + 1 => env k) i.val) = x :> (fun i : Fin n => env i.val) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have valu := ofFoundationTerm_eval t env
    change (Semiformula.ballLT t p).Evalb (fun i => env i.val) ↔ _
    rw [Semiformula.eval_ballLT]
    change (∀ x < Semiterm.valb (fun i => env i.val) t, p.Evalb (x :> fun i => env i.val)) ↔ _
    rw [valu]
    exact forall_congr' fun x => imp_congr_right fun _ => by rw [← extend]; exact meaning M (fun | 0 => x | k + 1 => env k)
  case hExs =>
    intro n p _ ih

    obtain ⟨ha,meaning⟩ := ih
    refine ⟨ha,fun M _ env => ?_⟩
    have extend (x : M) :
        (fun i : Fin (n+1) => (fun | 0 => x | k + 1 => env k) i.val) = x :> (fun i : Fin n => env i.val) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [Semiformula.eval_ex]
    exact exists_congr fun x => by rw [← extend]; exact meaning M (fun | 0 => x | k + 1 => env k)

/-- Compile a Foundation formula whose Σ₁ syntax has been established.
The witness is required at the API boundary, so unsupported universal quantifiers
cannot be silently accepted by a client. -/
def compileSigma {n : Nat} (φ : ArithmeticSemisentence n)
    (_ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : SigmaFormula :=
  SigmaCompiler.Internal.compileUnchecked φ

/-- Scope and interpretation are preserved for every accepted input. -/
theorem compileSigma_correct {n : Nat} (φ : ArithmeticSemisentence n)
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    (compileSigma φ h).bound n ∧ ∀ (M : Type) [ORingStructure M] (env : Nat → M),
      φ.Evalb (fun i => env i.val) ↔ (compileSigma φ h).value env :=
  SigmaCompiler.Internal.compileUnchecked_correct φ h

theorem sigma_representable {n : Nat} (φ : ArithmeticSemisentence n)
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    ∃ p : SigmaFormula, p.bound n ∧ ∀ (M : Type) [ORingStructure M] (env : Nat → M),
      φ.Evalb (fun i => env i.val) ↔ p.value env :=
  ⟨compileSigma φ h,compileSigma_correct φ h⟩

end OpenTuring.Logic.FirstOrder
