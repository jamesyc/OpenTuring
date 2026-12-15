module
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.Rewriting
public import OpenTuring.FirstOrder.ClosedQuotation

/-! The uniform internal formula map agrees with the external scoped syntax
interpretation on quoted finite formulas. This comparison supplies the
literal axiom images needed to instantiate the internal proof transport. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFormulaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]

/-- Closed external templates are invariant under internal parameter shift. -/
theorem quote_closed_shift {n : Nat} (body : Semisentence T n) :
    shift T (⌜body⌝ : V) = ⌜body⌝ := by
  have same : (Rew.shift : Rew T ℕ n ℕ n).comp (Rew.emb : Rew T Empty n ℕ n) =
      Rew.emb := by
    apply Rew.ext
    · intro i; simp [Rew.comp_app]
    · intro impossible; exact Empty.elim impossible
  rw [Sentence.quote_def,←FFL.FirstOrder.Semiformula.quote_shift]
  have bodySame : (Rewriting.shift (Rewriting.emb body) : Semiproposition T n) =
      Rewriting.emb body := by
    change Rew.shift ▹ (Rew.emb ▹ body) = Rew.emb ▹ body
    rw [←TransitiveRewriting.comp_app,same]
  rw [bodySame]

/-- A fixed template with arbitrary syntactic arguments is the actual
internal bound substitution of their codes into the template code. -/
theorem quote_embSubsts {k n : Nat} (body : Semisentence T k)
    (arguments : Fin k → SyntacticSemiterm T n) :
    (⌜Rew.embSubsts arguments ▹ body⌝ : V) =
      subst T (SemitermVec.val fun i => (⌜arguments i⌝ : Bootstrapping.Semiterm V T n)) ⌜body⌝ := by
  have same : (Rew.subst arguments).comp (Rew.emb : Rew T Empty k ℕ k) =
      Rew.embSubsts arguments := by
    apply Rew.ext
    · intro i; simp [Rew.comp_app]
    · intro impossible; exact Empty.elim impossible
  have formulaSame : Rew.embSubsts arguments ▹ body =
      (Rewriting.emb body : Semiproposition T k) ⇜ arguments := by
    unfold Rewriting.subst Rewriting.emb
    rw [←TransitiveRewriting.comp_app,same]
  rw [formulaSame]
  exact congrArg (fun p : Bootstrapping.Semiformula V T n => p.val)
    (FFL.FirstOrder.Semiformula.typed_quote_substs arguments (Rewriting.emb body))

variable [RelationalLanguage S V]

theorem term_quote (interpretation : TermInterpretation S T) {n : Nat}
    (term : SyntacticSemiterm S n) :
    (⌜interpretation.translate term⌝ : V) = ⌜term⌝ := by
  cases term with
  | bvar i => rfl
  | fvar i => rfl
  | @func k symbol arguments =>
    exact False.elim ((RelationalLanguage.noFunc (L := S) (V := V) (k : V) ⌜symbol⌝) (by simp))

theorem terms_quote (interpretation : TermInterpretation S T) {k n : Nat}
    (arguments : Fin k → SyntacticSemiterm S n) :
    (SemitermVec.val fun i => (⌜interpretation.translate (arguments i)⌝ : Bootstrapping.Semiterm V T n)) =
      SemitermVec.val (fun i => (⌜arguments i⌝ : Bootstrapping.Semiterm V S n)) := by
  change matrixToVec (fun i => (⌜interpretation.translate (arguments i)⌝ : V)) =
    matrixToVec (fun i => (⌜arguments i⌝ : V))
  exact congrArg matrixToVec (funext fun i => term_quote interpretation (arguments i))

namespace Templates
variable (templates : Templates S T V) (interpretation : FormulaInterpretation S T)

/-- Literal agreement of the finite external relation templates with the
arithmetically defined template family. -/
def Quotes : Prop := ∀ {k : Nat} (symbol : S.Rel k),
  templates.code (k : V) ⌜symbol⌝ = ⌜interpretation.relation symbol⌝

theorem formula_quote (quoted : templates.Quotes interpretation) {n : Nat}
    (p : Semiproposition S n) :
    templates.formula (⌜p⌝ : V) = ⌜interpretation.translate p⌝ := by
  induction p using FFL.FirstOrder.Semiformula.rec' with
  | hrel symbol values =>
    rw [FFL.FirstOrder.Semiformula.quote_rel,templates.formula_rel (by simp) (by simp),
      atom,quoted symbol,interpretation.translate_rel,quote_embSubsts,
      terms_quote interpretation.terms values]
  | hnrel symbol values =>
    rw [FFL.FirstOrder.Semiformula.quote_nrel,templates.formula_nrel (by simp) (by simp),
      atom,quoted symbol,interpretation.translate_nrel]
    have same := quote_embSubsts (V := V) (interpretation.relation symbol)
      (fun i => interpretation.terms.translate (values i))
    rw [terms_quote interpretation.terms values] at same
    simp only [FFL.FirstOrder.Semiformula.quote_def,LCWQIsoGödelQuote.neg,Bootstrapping.Semiformula.val_neg]
    exact congrArg (neg T) same.symm
  | hverum => simp
  | hfalsum => simp
  | hand p q ihp ihq =>
    rw [FFL.FirstOrder.Semiformula.quote_and,templates.formula_and
      (by simpa using (FFL.FirstOrder.Semiformula.quote_isSemiformula (V := V) p).isUFormula)
      (by simpa using (FFL.FirstOrder.Semiformula.quote_isSemiformula (V := V) q).isUFormula),
      LogicalConnective.HomClass.map_and,FFL.FirstOrder.Semiformula.quote_and,ihp,ihq]
  | hor p q ihp ihq =>
    rw [FFL.FirstOrder.Semiformula.quote_or,templates.formula_or
      (by simpa using (FFL.FirstOrder.Semiformula.quote_isSemiformula (V := V) p).isUFormula)
      (by simpa using (FFL.FirstOrder.Semiformula.quote_isSemiformula (V := V) q).isUFormula),
      LogicalConnective.HomClass.map_or,FFL.FirstOrder.Semiformula.quote_or,ihp,ihq]
  | hall p ih =>
    rw [FFL.FirstOrder.Semiformula.quote_all,templates.formula_all
      (by simpa using (FFL.FirstOrder.Semiformula.quote_isSemiformula (V := V) p).isUFormula),
      interpretation.translate_all,FFL.FirstOrder.Semiformula.quote_all,ih]
  | hexs p ih =>
    rw [FFL.FirstOrder.Semiformula.quote_ex,templates.formula_exs
      (by simpa using (FFL.FirstOrder.Semiformula.quote_isSemiformula (V := V) p).isUFormula),
      interpretation.translate_exs,FFL.FirstOrder.Semiformula.quote_ex,ih]

theorem formula_quote_closed (quoted : templates.Quotes interpretation) {n : Nat}
    (p : Semisentence S n) :
    templates.formula (⌜p⌝ : V) = ⌜interpretation.translate p⌝ := by
  rw [Sentence.quote_def,templates.formula_quote interpretation quoted,interpretation.translate_emb]
  rfl

end Templates
end OpenTuring.FirstOrder.InternalFormulaInterpretation
