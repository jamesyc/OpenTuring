module
public import OpenTuring.Arithmetic.Interpretation.CodedRelational
public import OpenTuring.Arithmetic.Interpretation.Templates
public import OpenTuring.FirstOrder.RelationalLanguage
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import Foundation.FirstOrder.Arithmetic.HFS.PRF
@[expose] public section
/-! # Interpreting arithmetic formula interpretation

An `Interp` gives target-language templates for the domain of numbers, equality,
order, zero, one, addition and multiplication (semisentences), each
with a first argument `e` (a marker selecting one model), and a marker template.
Inside a model of arithmetic, `J ε n p` translates an internal ℒₒᵣ semiformula
with `n` bound variables into a target-language semiformula with the same bound
variables:
* a term `t` becomes its graph `G n t`, a target-language semiformula whose `#0` is the
  value and whose `#(j+1)` is the term's `#j`; compound terms quantify the values
  of their two arguments;
* an atom `R(t₀, t₁)` is `∃∃ (G t₀ ∧ G t₁ ∧ R(#1, #0))` with the graphs re-indexed;
* quantifiers are relativized to the domain template.
The marker `ε` is a target-language term; it is shifted past every new bound variable.
Template codes are fixed numerals; re-indexing uses `subst` with vectors of
consecutive bound variables. -/
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp Target)

noncomputable def funcG (ε n k g w : V) : V :=
  if k = 2 ∧ g = addIndex then binG (Target := Target) (tq ι.add) ε n w.[0] w.[1]
  else if k = 2 ∧ g = mulIndex then binG (Target := Target) (tq ι.mul) ε n w.[0] w.[1]
  else if k = 0 ∧ g = zeroIndex then un (Target := Target) (tq ι.zero) (bs (Target := Target) ε) ^#0
  else if k = 0 ∧ g = oneIndex then un (Target := Target) (tq ι.one) (bs (Target := Target) ε) ^#0
  else 0

end

namespace Graph

noncomputable def funcDef (ι : Interp Target) : 𝚺ᴬ₁.Semisentence 7 := .mkSigma “y k g v w n e.
    (k = 2 ∧ g = ↑addIndex → ∃ a, !nthDef a w 0 ∧ ∃ b, !nthDef b w 1 ∧
      !(binGDef (Target := Target) (tq ι.add)) y e n a b) ∧
    (¬(k = 2 ∧ g = ↑addIndex) → k = 2 ∧ g = ↑mulIndex →
      ∃ a, !nthDef a w 0 ∧ ∃ b, !nthDef b w 1 ∧ !(binGDef (Target := Target) (tq ι.mul)) y e n a b) ∧
    (¬(k = 2 ∧ g = ↑addIndex) → ¬(k = 2 ∧ g = ↑mulIndex) → k = 0 ∧ g = ↑zeroIndex →
      ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧ ∃ b₀, !qqBvarDef b₀ 0 ∧ !(unDef (Target := Target) (tq ι.zero)) y e₁ b₀) ∧
    (¬(k = 2 ∧ g = ↑addIndex) → ¬(k = 2 ∧ g = ↑mulIndex) → ¬(k = 0 ∧ g = ↑zeroIndex) →
      k = 0 ∧ g = ↑oneIndex →
      ∃ e₁, !(bsDef (Target := Target)) e₁ e ∧ ∃ b₀, !qqBvarDef b₀ 0 ∧ !(unDef (Target := Target) (tq ι.one)) y e₁ b₀) ∧
    (¬(k = 2 ∧ g = ↑addIndex) → ¬(k = 2 ∧ g = ↑mulIndex) → ¬(k = 0 ∧ g = ↑zeroIndex) →
      ¬(k = 0 ∧ g = ↑oneIndex) → y = 0)”

noncomputable def blueprint (ι : Interp Target) : Language.TermRec.Blueprint 2 :=
  CodedRelational.termBlueprint ι.toRelationalTemplates.equality (funcDef ι)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp Target)

lemma func_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin 6 → V => funcG ι (v 5) (v 4) (v 0) (v 1) (v 3)) (funcDef ι) := .mk fun v => by
  simp only [funcDef]
  simp [(binG_defined (Target := Target) (V := V) _).iff, (un_defined (Target := Target) (V := V) _).iff, bs_defined.iff,
    numeral_eq_natCast]
  unfold funcG
  split_ifs <;> simp_all; tauto

noncomputable def construction : Language.TermRec.Construction V (blueprint ι) :=
  CodedRelational.termConstruction ι.toRelationalTemplates.equality (fun p k g _ w => funcG ι (p 1) (p 0) k g w)
    (funcDef ι) (func_defined ι)

end Graph

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp Target)

/-- The graph of a term with `n` bound variables, at the marker `ε`. -/
noncomputable def G (ε n t : V) : V := CodedRelational.termGraph ℒₒᵣ (Graph.construction ι) ε n t

@[simp] lemma G_bvar (ε n z : V) : G ι ε n ^#z = CodedRelational.eqAt ι.eq (bs (Target := Target) ε) ^#0 ^#(z + 1) := by
  unfold G CodedRelational.termGraph
  rw [(Graph.construction ι).result_bvar (L := ℒₒᵣ) (param := ![n, ε]) z]
  rfl

@[simp] lemma G_fvar (ε n x : V) : G ι ε n ^&x = CodedRelational.eqAt ι.eq (bs (Target := Target) ε) ^#0 ^&x := by
  unfold G CodedRelational.termGraph
  rw [(Graph.construction ι).result_fvar (L := ℒₒᵣ) (param := ![n, ε]) x]
  rfl

end

end OpenTuring.Arithmetic.Interpretation
