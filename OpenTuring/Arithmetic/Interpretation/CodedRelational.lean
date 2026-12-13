module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Typed
public import Foundation.FirstOrder.Arithmetic.HFS.PRF

@[expose] public section

/-! Coded term and formula recursion for relational interpretations with a marker. -/

namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

/-- The code of a template. -/
noncomputable def tq {k : ℕ} (φ : Semisentence Target k) : ℕ := Encodable.encode φ

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma tq_eq {k : ℕ} (φ : Semisentence Target k) : ((tq φ : ℕ) : V) = ⌜φ⌝ :=
  (Sentence.quote_eq_encode φ).symm

end

/-! ## Consecutive bound variables -/

namespace Idv

noncomputable def blueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 0”
  succ := .mkSigma “y v n. !(qVecGraph Target) y v”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def construction : PR.Construction V (blueprint (Target := Target)) where
  zero _ := 0
  succ _ _ v := qVec Target v
  zero_defined := .mk fun v => by simp [blueprint]
  succ_defined := .mk fun v => by simp [blueprint, qVec.defined.iff]

end Idv

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `idv n = [#0, …, #(n-1)]`. -/
noncomputable def idv (n : V) : V := (Idv.construction (Target := Target)).result ![] n

@[simp] lemma idv_zero : idv (Target := Target) (0 : V) = 0 := by simp [idv, Idv.construction]
@[simp] lemma idv_succ (n : V) : idv (Target := Target) (n + 1) = qVec Target (idv (Target := Target) n) := by
  simp [idv, Idv.construction]

noncomputable def idvDef : 𝚺ᴬ₁.Semisentence 2 := (Idv.blueprint (Target := Target)).resultDef

instance idv_defined : 𝚺ᴬ₁-Function₁ (idv (Target := Target) : V → V) via (idvDef (Target := Target)) := .mk fun v => by
  have h := (Idv.construction (V := V) (Target := Target)).result_defined_iff v
  simpa [idvDef, idv, Matrix.empty_eq] using h

instance idv_definable : 𝚺ᴬ₁-Function₁ (idv (Target := Target) : V → V) := idv_defined.to_definable
instance idv_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (idv (Target := Target) : V → V) := .of_sigmaOne idv_definable

/-- The internally coded vector `[#d, …, #(n+d-1)]`, for any standard binder offset. -/
noncomputable def boundVars : ℕ → V → V
  | 0, n => idv (Target := Target) n
  | d + 1, n => termBShiftVec Target n (boundVars d n)

noncomputable def boundVarsDef : ℕ → 𝚺ᴬ₁.Semisentence 2
  | 0 => idvDef (Target := Target)
  | d + 1 => .mkSigma
    “y n. ∃ b, !(boundVarsDef d) b n ∧ !(termBShiftVecGraph Target) y n b”

instance boundVars_defined (d : ℕ) :
    𝚺ᴬ₁-Function₁ (boundVars (Target := Target) d : V → V)
      via (boundVarsDef (Target := Target) d) := by
  induction d with
  | zero => exact idv_defined
  | succ d ih =>
    exact .mk fun v => by
      simp [boundVarsDef, boundVars, ih.iff, termBShiftVec.defined.iff]

end

/-! ## Term graphs -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The marker shifted past one new bound variable. -/
noncomputable def bs (ε : V) : V := termBShift Target ε

/-- A unary template (zero, one, domain) at a marker and a term. -/
noncomputable def un (op : ℕ) (ε a : V) : V := subst Target (ε ∷ a ∷ 0) (op : V)

/-- A binary operation: `∃∃ (G a [#1] ∧ G b [#0] ∧ op(e, #1, #0, #2))`; `ε` is the marker for
terms with `n` bound variables. -/
noncomputable def binG (op : ℕ) (ε n a b : V) : V :=
  ^∃ ^∃ ((subst Target (^#1 ∷ boundVars (Target := Target) 3 n) a ^⋏ subst Target (^#0 ∷ boundVars (Target := Target) 3 n) b) ^⋏
    subst Target (bs (Target := Target) (bs (Target := Target) (bs (Target := Target) ε)) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ 0) (op : V))

end

noncomputable def bsDef : 𝚺ᴬ₁.Semisentence 2 := termBShiftGraph Target

noncomputable def unDef (op : ℕ) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y e a. ∃ w₁, !adjoinDef w₁ a 0 ∧ ∃ w, !adjoinDef w e w₁ ∧ !(substsGraph Target) y w ↑op”

noncomputable def binGDef (op : ℕ) : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y e n a b. ∃ v, !(boundVarsDef (Target := Target) 3) v n ∧ ∃ b₁, !qqBvarDef b₁ 1 ∧ ∃ b₀, !qqBvarDef b₀ 0 ∧
    ∃ b₂, !qqBvarDef b₂ 2 ∧ ∃ l, !adjoinDef l b₁ v ∧ ∃ r, !adjoinDef r b₀ v ∧
    ∃ sa, !(substsGraph Target) sa l a ∧ ∃ sb, !(substsGraph Target) sb r b ∧
    ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧ ∃ e₂, !(bsDef (Target := Target)) e₂ e₁ ∧ ∃ e₃, !(bsDef (Target := Target)) e₃ e₂ ∧
    ∃ t₃, !adjoinDef t₃ b₂ 0 ∧ ∃ t₂, !adjoinDef t₂ b₀ t₃ ∧ ∃ t₁, !adjoinDef t₁ b₁ t₂ ∧
    ∃ t₀, !adjoinDef t₀ e₃ t₁ ∧
    ∃ o, !(substsGraph Target) o t₀ ↑op ∧ ∃ c₁, !qqAndDef c₁ sa sb ∧ ∃ c₂, !qqAndDef c₂ c₁ o ∧
    ∃ x, !qqExsDef x c₂ ∧ !qqExsDef y x”

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma bs_defined : 𝚺ᴬ₁-Function₁ (bs (Target := Target) : V → V) via (bsDef (Target := Target)) := termBShift.defined (L := Target)

instance bs_definable : 𝚺ᴬ₁-Function₁ (bs (Target := Target) : V → V) := bs_defined.to_definable
instance bs_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (bs (Target := Target) : V → V) := .of_sigmaOne bs_definable

lemma un_defined (op : ℕ) : 𝚺ᴬ₁-Function₂ (un (Target := Target) op : V → V → V) via (unDef (Target := Target)) op := .mk fun v => by
  simp [unDef, un, subst.defined.iff, numeral_eq_natCast]

lemma binG_defined (op : ℕ) : 𝚺ᴬ₁-Function₄ (binG (Target := Target) op : V → V → V → V → V) via (binGDef (Target := Target)) op :=
  .mk fun v => by
    simp [binGDef, binG, (boundVars_defined 3).iff, subst.defined.iff, bs_defined.iff, numeral_eq_natCast]

end

namespace CodedRelational

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Instantiate a marker-specific equality template. -/
noncomputable def eqAt (equality : Semisentence Target 3) (ε a b : V) : V := subst Target (ε ∷ a ∷ b ∷ 0) (tq equality : V)

end

noncomputable def eqAtDef (equality : Semisentence Target 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y e a b. ∃ w₂, !adjoinDef w₂ b 0 ∧ ∃ w₁, !adjoinDef w₁ a w₂ ∧ ∃ w, !adjoinDef w e w₁ ∧
    !(substsGraph Target) y w ↑(tq equality)”

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (equality : Semisentence Target 3)

lemma eqAt_defined : 𝚺ᴬ₁-Function₃ (eqAt equality : V → V → V → V) via eqAtDef equality := .mk fun v => by
  simp [eqAtDef, eqAt, subst.defined.iff, numeral_eq_natCast]

end

noncomputable def bvarDef (equality : Semisentence Target 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma “y z n e.
    ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧ ∃ b₀, !qqBvarDef b₀ 0 ∧ ∃ b, !qqBvarDef b (z + 1) ∧
      !(eqAtDef equality) y e₁ b₀ b”

noncomputable def fvarDef (equality : Semisentence Target 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma “y x n e.
    ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧ ∃ b₀, !qqBvarDef b₀ 0 ∧ ∃ b, !qqFvarDef b x ∧ !(eqAtDef equality) y e₁ b₀ b”

/-- Relationalize source terms with an equality template and an arity-aware function handler. -/
noncomputable def termBlueprint (equality : Semisentence Target 3)
    (func : 𝚺ᴬ₁.Semisentence 7) : Language.TermRec.Blueprint 2 where
  bvar := bvarDef equality
  fvar := fvarDef equality
  func := func

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (equality : Semisentence Target 3)

lemma bvar_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin 3 → V => eqAt equality (bs (Target := Target) (v 2)) ^#0 ^#(v 0 + 1)) (bvarDef equality) := .mk fun v => by
  simp [bvarDef, (eqAt_defined (V := V) equality).iff, bs_defined.iff]

lemma fvar_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin 3 → V => eqAt equality (bs (Target := Target) (v 2)) ^#0 ^&(v 0)) (fvarDef equality) := .mk fun v => by
  simp [fvarDef, (eqAt_defined (V := V) equality).iff, bs_defined.iff]

/-- The handler receives the scope and marker, source arity and symbol code, and both the original
argument vector and the recursively translated graph vector. -/
noncomputable def termConstruction
    (func : (Fin 2 → V) → V → V → V → V → V) (funcDef : 𝚺ᴬ₁.Semisentence 7)
    (hFunc : 𝚺ᴬ₁.DefinedFunction (fun v : Fin 6 → V => func (v ·.succ.succ.succ.succ) (v 0) (v 1) (v 2) (v 3)) funcDef) :
    Language.TermRec.Construction V (termBlueprint equality funcDef) where
  bvar p z := eqAt equality (bs (Target := Target) (p 1)) ^#0 ^#(z + 1)
  fvar p x := eqAt equality (bs (Target := Target) (p 1)) ^#0 ^&x
  func := func
  bvar_defined := bvar_defined equality
  fvar_defined := fvar_defined equality
  func_defined := hFunc

end


/-- Formula recursion for any atom implementation, with guarded quantifiers at the marker. -/
noncomputable def formulaBlueprint (domain : Semisentence Target 2)
    (atom : 𝚺ᴬ₁.Semisentence 5) : UformulaRec1.Blueprint where
  rel := atom
  nrel := .mkSigma “y q k R v. ∃ a, !atom a q k R v ∧ !(negGraph Target) y a”
  verum := .mkSigma “y q. !qqVerumDef y”
  falsum := .mkSigma “y q. !qqFalsumDef y”
  and := .mkSigma “y q p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y q p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  all := .mkSigma “y q p₁ ys. ∃ r, !nthDef r ys 0 ∧ ∃ e, !pi₂Def e q ∧ ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧
    ∃ b₀, !qqBvarDef b₀ 0 ∧ ∃ dm, !(unDef (Target := Target) (tq domain)) dm e₁ b₀ ∧ ∃ d, !(negGraph Target) d dm ∧
    ∃ c, !qqOrDef c d r ∧ !qqAllDef y c”
  exs := .mkSigma “y q p₁ ys. ∃ r, !nthDef r ys 0 ∧ ∃ e, !pi₂Def e q ∧ ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧
    ∃ b₀, !qqBvarDef b₀ 0 ∧ ∃ dm, !(unDef (Target := Target) (tq domain)) dm e₁ b₀ ∧ ∃ c, !qqAndDef c dm r ∧
    !qqExsDef y c”
  allChanges := .mkSigma “q' q i. ∃ n, !pi₁Def n q ∧ ∃ e, !pi₂Def e q ∧ ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧
    !pairDef q' (n + 1) e₁”
  exsChanges := .mkSigma “q' q i. ∃ n, !pi₁Def n q ∧ ∃ e, !pi₂Def e q ∧ ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧
    !pairDef q' (n + 1) e₁”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Extend a certified arity-aware atom handler through all formula constructors. -/
noncomputable def formulaConstruction (domain : Semisentence Target 2)
    (atom : V → V → V → V → V) (atomDef : 𝚺ᴬ₁.Semisentence 5)
    (hAtom : 𝚺ᴬ₁-Function₄ atom via atomDef) :
    UformulaRec1.Construction V (formulaBlueprint domain atomDef) where
  rel := atom
  nrel q k R v := neg Target (atom q k R v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ y₁ y₂ := y₁ ^⋏ y₂
  or _ _ _ y₁ y₂ := y₁ ^⋎ y₂
  all q _ ys := ^∀ (neg Target (un (Target := Target) (tq domain) (bs (Target := Target) (π₂ q)) ^#0) ^⋎ ys.[0])
  exs q _ ys := ^∃ (un (Target := Target) (tq domain) (bs (Target := Target) (π₂ q)) ^#0 ^⋏ ys.[0])
  allChanges q _ := ⟪π₁ q + 1, bs (Target := Target) (π₂ q)⟫
  exsChanges q _ := ⟪π₁ q + 1, bs (Target := Target) (π₂ q)⟫
  rel_defined := hAtom
  nrel_defined := .mk fun v => by
    simp [formulaBlueprint, hAtom.iff, neg.defined.iff]
  verum_defined := .mk fun v => by simp [formulaBlueprint]
  falsum_defined := .mk fun v => by simp [formulaBlueprint]
  and_defined := .mk fun v => by simp [formulaBlueprint]
  or_defined := .mk fun v => by simp [formulaBlueprint]
  all_defined := .mk fun v => by
    simp [formulaBlueprint, neg.defined.iff, (un_defined (Target := Target) (V := V) _).iff, bs_defined.iff]
  exs_defined := .mk fun v => by
    simp [formulaBlueprint, (un_defined (Target := Target) (V := V) _).iff, bs_defined.iff]
  allChanges_defined := .mk fun v => by simp [formulaBlueprint, bs_defined.iff]
  exChanges_defined := .mk fun v => by simp [formulaBlueprint, bs_defined.iff]

variable (Source : Language) [Source.Encodable] [Source.LORDefinable]

/-- Execute a source term recursion initialized with the arity context and marker. -/
noncomputable def termGraph {blueprint : Language.TermRec.Blueprint 2}
    (kernel : Language.TermRec.Construction V blueprint) (marker arity term : V) : V :=
  kernel.result Source ![arity, marker] term

/-- Execute guarded formula recursion over an arbitrary coded source language. -/
noncomputable def translate {blueprint : UformulaRec1.Blueprint}
    (kernel : UformulaRec1.Construction V blueprint) (marker arity formula : V) : V :=
  kernel.result Source ⟪arity, marker⟫ formula

/-- Expose a coded translation using typed marker and source formula inputs. -/
noncomputable def translateTyped {blueprint : UformulaRec1.Blueprint}
    (kernel : UformulaRec1.Construction V blueprint)
    (valid : ∀ {n : ℕ} (e : Bootstrapping.Semiterm V Target n)
      (p : Bootstrapping.Semiformula V Source n),
      IsSemiformula Target (n : V) (translate Source kernel e.val (n : V) p.val))
    {n : ℕ} (marker : Bootstrapping.Semiterm V Target n)
    (formula : Bootstrapping.Semiformula V Source n) : Bootstrapping.Semiformula V Target n :=
  ⟨translate Source kernel marker.val (n : V) formula.val, valid marker formula⟩

@[simp] theorem translateTyped_val {blueprint : UformulaRec1.Blueprint}
    (kernel : UformulaRec1.Construction V blueprint) (valid)
    {n : ℕ} (marker : Bootstrapping.Semiterm V Target n)
    (formula : Bootstrapping.Semiformula V Source n) :
    (translateTyped Source kernel valid marker formula).val =
      translate Source kernel marker.val (n : V) formula.val := rfl

variable {Source}

noncomputable def translateDef (Source : Language) [Source.Encodable] [Source.LORDefinable]
    (blueprint : UformulaRec1.Blueprint) : 𝚺ᴬ₁.Semisentence 4 :=
  .mkSigma “y e n p. ∃ q, !pairDef q n e ∧ !(blueprint.result Source) y q p”

lemma translate_defined {blueprint : UformulaRec1.Blueprint}
    (kernel : UformulaRec1.Construction V blueprint) :
    𝚺ᴬ₁-Function₃ (translate Source kernel) via translateDef Source blueprint := .mk fun v => by
  simp [translateDef, translate, (kernel.result_defined (L := Source)).iff]

noncomputable def termGraphDef (Source : Language) [Source.Encodable] [Source.LORDefinable]
    (blueprint : Language.TermRec.Blueprint 2) : 𝚺ᴬ₁.Semisentence 4 :=
  (blueprint.result Source).rew (Rew.subst ![#0, #3, #2, #1])

theorem termGraph_defined {blueprint : Language.TermRec.Blueprint 2}
    (kernel : Language.TermRec.Construction V blueprint) :
    𝚺ᴬ₁-Function₃ (termGraph Source kernel) via termGraphDef Source blueprint := .mk fun v => by
  have h := (kernel.result_defined (L := Source)).iff (v := ![v 0, v 3, v 2, v 1])
  have tail : (fun i : Fin 2 => (![v 0, v 3, v 2, v 1] : Fin 4 → V) i.succ.succ) = ![v 2, v 1] := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  simp only [termGraphDef, Bounding.HierarchySymbol.Semiformula.val_rew, Semiformula.eval_rew,
    Function.comp_def]
  simpa [termGraph, tail, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

theorem equality_valid (equality : Semisentence Target 3) {ε n a b : V}
    (marker : IsSemiterm Target n ε) (ha : IsSemiterm Target n a) (hb : IsSemiterm Target n b) :
    IsSemiformula Target n (eqAt equality ε a b) := by
  have h : IsSemiformula Target 3 (tq equality : V) := by
    rw [tq_eq]
    simpa only [Nat.cast_ofNat] using (Sentence.quote_isSemiformula (V := V) equality)
  exact h.subst (m := n) (by
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
    simp [marker, ha, hb])

end CodedRelational

end OpenTuring.Arithmetic.Interpretation
