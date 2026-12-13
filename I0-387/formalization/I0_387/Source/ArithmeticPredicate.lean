module
public import OpenTuring.Calculus.SevenHead.Books.Arithmetic
public import I0_387.Arithmetic.SymbolicCodes
public import I0_387.Source.CodedAX
public import I0_387.Source.NativeRules

@[expose] public section

/-! Explicit small arithmetic definitions for the parametric native calculus.
Axiom codes are parameters; every proof index belongs to the model. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native.ArithmeticPredicate
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0_387 I0_387.Source OpenTuring.Calculus.SevenHead.Books
open OpenTuring.Calculus.TaggedExpressions
open OpenTuring.ArithmeticSequence
open OpenTuring.Calculus.SevenHead.Books.Arithmetic (sequences)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable abbrev constructors : AX.Constructors V := NativeRules.constructors (modelCodes 4)
noncomputable abbrev Prov (order : Bool) (choice rank : V) :=
  CodedAX.Prov sequences constructors order choice rank

theorem line_iff (order : Bool) (choice rank book i f : V) :
    Line sequences (CodedAX.operators constructors) (CodedAX.presentation constructors order choice rank) book i f ↔
      f = 0 ∨ f = choice ∨ f = rank ∨
      (∃ a b c x, f ∈ axHeads constructors order a b c x) ∨
      (∃ a b c, c ≠ a ∧ c ≠ b ∧ f = axGuard constructors order a b c) ∨
      (∃ label j, j < i ∧ f = modelTag 4 2 label (znth book j)) ∨
      (∃ j, j < i ∧ ∃ k, k < i ∧ znth book k = modelTag 4 0 (znth book j) f) := by
  constructor
  · intro proof
    cases proof with
    | truth => exact .inl rfl
    | firstAxiom => exact .inr (.inl rfl)
    | secondAxiom => exact .inr (.inr (.inl rfl))
    | head a b c x f member => exact .inr (.inr (.inr (.inl ⟨a,b,c,x,member⟩)))
    | bundle a b c ca cb => exact .inr (.inr (.inr (.inr (.inl ⟨a,b,c,ca,cb,rfl⟩))))
    | gen label j earlier => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨label,j,earlier,rfl⟩)))))
    | mp a f j k hj hk p q =>
      change znth book j = a at p
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨j,hj,k,hk,by rw [p]; exact q⟩)))))
  · rintro (rfl | rfl | rfl | ⟨a,b,c,x,h⟩ | ⟨a,b,c,ca,cb,rfl⟩ |
      ⟨label,j,hj,rfl⟩ | ⟨j,hj,k,hk,h⟩)
    · exact .truth
    · exact .firstAxiom
    · exact .secondAxiom
    · exact .head a b c x _ h
    · exact .bundle a b c ca cb
    · exact .gen label j hj
    · exact .mp _ _ j k hj hk rfl h

theorem heads_iff (order : Bool) (a b c x f : V) :
    f ∈ axHeads constructors order a b c x ↔ f ∈ AX.heads constructors a b c x := by
  cases order
  · rfl
  · exact (AX.reorder_perm constructors a b c x).mem_iff


def headSlots : Fin 10 → Fin 5 := ![0, 1, 2, 3, 4, 1, 1, 1, 1, 1]

def headGraphs : List (CounterExpr 9) → 𝚺ᴬ₁.Semisentence 5
  | [] => .mkSigma “out a b c x. ⊥”
  | expr :: rest => .mkSigma ((CounterExpr.graphOn expr headSlots).val ⋎ (headGraphs rest).val)

def headsDef : 𝚺ᴬ₁.Semisentence 5 :=
  headGraphs (AX.heads (NativeRules.constructors (expressionCodes 4)) (.input 0) (.input 1) (.input 2) (.input 3))

private theorem headGraphs_eval (exprs : List (CounterExpr 9)) (v : Fin 5 → V) :
    (headGraphs exprs).val.Evalb v ↔
      ∃ expr ∈ exprs, v 0 = CounterExpr.modelEval (fun i => v (headSlots i.succ)) expr := by
  induction exprs with
  | nil => simp [headGraphs]
  | cons expr rest ih =>
    have shape : (headGraphs (expr :: rest)).val = (CounterExpr.graphOn expr headSlots).val ⋎ (headGraphs rest).val := rfl
    simp only [shape, LogicalConnective.HomClass.map_or, CounterExpr.graphOn_eval,
      ih, List.mem_cons, exists_eq_or_imp, show headSlots 0 = 0 from rfl]
    rfl

theorem headsDef_eval (f a b c x : V) :
    headsDef.val.Evalb ![f, a, b, c, x] ↔ f ∈ AX.heads constructors a b c x := by
  let v : Fin 5 → V := ![f, a, b, c, x]
  let evaluate := CounterExpr.modelEval (fun i => v (headSlots i.succ))
  let expressions : List (CounterExpr 9) :=
    AX.heads (NativeRules.constructors (expressionCodes 4)) (.input 0) (.input 1) (.input 2) (.input 3)
  have same : expressions.map evaluate = AX.heads constructors a b c x :=
    by simp only [expressions, evaluate, AX.heads, NativeRules.constructors, constructors, expressionCodes, modelCodes, AX.ex, AX.neg, List.map_cons, List.map_nil, CounterExpr.modelEval, Nat.cast_one]; rfl
  change (headGraphs expressions).val.Evalb v ↔ _
  rw [headGraphs_eval, ← same]
  exact ⟨fun ⟨e, found, eq⟩ => List.mem_map.mpr ⟨e, found, eq.symm⟩,
    fun h => by obtain ⟨e, found, eq⟩ := List.mem_map.mp h; exact ⟨e, found, eq.symm⟩⟩

def lineDef (order : Bool) : 𝚺ᴬ₁.Semisentence 5 :=
  .mkSigma “f book line choice rank.
    f = 0 ∨ f = choice ∨ f = rank ∨
    (∃ a b c x, !headsDef f a b c x) ∨
    (∃ a b c, c ≠ a ∧ c ≠ b ∧ !(SymbolicCodes.guardGraph order) f a b c) ∨
    (∃ label, ∃ prior < line, ∃ a, !znthDef a book prior ∧ !(tagDef 4 2) f label a) ∨
    (∃ i < line, ∃ j < line, ∃ a p, !znthDef a book i ∧ !znthDef p book j ∧ !(tagDef 4 0) p a f)”

def bookDef (order : Bool) : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “formula choice rank. ∃ book length, :Seq book ∧ !lhDef length book ∧
    (∃ line < length, !znthDef formula book line) ∧
    ∀ line < length, ∃ f, !znthDef f book line ∧ !(lineDef order) f book line choice rank”

theorem numeral_operator (v : Fin 0 → V) (n : Nat) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = (n : V) := by
  rw [show v = (![] : Fin 0 → V) from Subsingleton.elim _ _,
    Tarski.Structure.numeral_eq_numeral, numeral_eq_natCast]

theorem line_eval (order : Bool) (f book line choice rank : V) :
    (lineDef order).val.Evalb ![f,book,line,choice,rank] ↔
      Line sequences (CodedAX.operators constructors) (CodedAX.presentation constructors order choice rank) book line f := by
  have heads (f a b c x : V) : headsDef.val.Eval
      (f :> a :> b :> c :> fun _ : Fin 1 => x) Empty.elim ↔
      f ∈ AX.heads constructors a b c x := by
    simpa only [Matrix.vec_single_eq_const]
      using headsDef_eval f a b c x
  have guard (f a b c : V) : (SymbolicCodes.guardGraph order).val.Eval
      (f :> a :> b :> fun _ : Fin 1 => c) Empty.elim ↔ f = axGuard constructors order a b c := by
    simpa only [Matrix.vec_single_eq_const] using SymbolicCodes.guardGraph_eval order f a b c
  have tag (k : Nat) (f a b : V) : (tagDef 4 k).val.Eval
      (f :> a :> fun _ : Fin 1 => b) Empty.elim ↔ f = modelTag 4 k a b := by
    simpa only [Matrix.vec_single_eq_const] using tagDef_eval 4 k f a b
  rw [line_iff]
  simp only [heads_iff]
  simp [lineDef, heads, guard, tag, znth_defined.iff, numeral_operator, 
    Matrix.comp_vecCons', Function.comp_def]

theorem book_eval (order : Bool) (f choice rank : V) :
    (bookDef order).val.Evalb ![f,choice,rank] ↔ Prov order choice rank f := by
  have read (f book line choice rank : V) : (lineDef order).val.Eval
      (f :> book :> line :> choice :> fun _ : Fin 1 => rank) Empty.elim ↔
      Line sequences (CodedAX.operators constructors) (CodedAX.presentation constructors order choice rank) book line f := by
    simpa only [Matrix.vec_single_eq_const] using line_eval order f book line choice rank
  unfold Prov CodedAX.Prov
  rw [OpenTuring.Calculus.SevenHead.Books.Arithmetic.proves_iff]
  simp [bookDef, lh_defined.iff, znth_defined.iff, read, Matrix.comp_vecCons', Function.comp_def, eq_comm, and_comm]

theorem prov_relation (order : Bool) :
    𝚺ᴬ₁-Relation₃[V] (fun f choice rank => Prov order choice rank f) := by
  have h : 𝚺ᴬ₁-Relation₃[V] (fun f choice rank => Prov order choice rank f) via bookDef order := .mk (by
    intro v
    have shape : v = ![v 0,v 1,v 2] := by funext i; match i with | 0 | 1 | 2 => rfl
    conv_lhs => rw [shape]
    exact book_eval _ _ _ _)
  exact h.to_definable

theorem prov_defined (order : Bool) (choice rank : V) :
    𝚺ᴬ₁-Predicate[V] (Prov order choice rank) := by
  exact Bounding.HierarchySymbol.DefinableRel₃.comp
    (P := fun f choice rank => Prov order choice rank f)
    (f₁ := fun v : Fin 1 → V => v 0) (f₂ := fun _ => choice) (f₃ := fun _ => rank)
    (prov_relation (V := V) order)
    (Bounding.HierarchySymbol.DefinableFunction.var 0)
    (Bounding.HierarchySymbol.DefinableFunction.const choice)
    (Bounding.HierarchySymbol.DefinableFunction.const rank)

end I0_387Native.ArithmeticPredicate
