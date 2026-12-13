module
public import OpenTuring.FirstOrder.Relationalization.Formulas
@[expose] public section

namespace OpenTuring.FirstOrder.Relationalization

open FFL FFL.FirstOrder

variable {L : Language}

def operationAtom {n k : Nat} (symbol : L.Func k)
    (values : Fin (k+1) → ClosedSemiterm (GraphLanguage L) n) : Semisentence (GraphLanguage L) n :=
  .rel (.operation symbol) values

def operationTotal {k : Nat} (symbol : L.Func k) : FFL.FirstOrder.Sentence (GraphLanguage L) :=
  ∀¹* (∃¹ operationAtom symbol Semiterm.bvar)

variable [L.Eq]

def operationUnique {k : Nat} (symbol : L.Func k) : FFL.FirstOrder.Sentence (GraphLanguage L) :=
  ∀¹* (operationAtom symbol (.bvar 0 :> fun i => .bvar i.succ.succ) 🡒
    operationAtom symbol (.bvar 1 :> fun i => .bvar i.succ.succ) 🡒
    .rel (.relation (Language.Eq.eq (L := L))) ![.bvar 0,.bvar 1])

section Semantics

variable {A : Type*} [Tarski.Structure (GraphLanguage L) A]

omit [L.Eq] in
theorem graphSymbol_eval {k n : Nat} (symbol : GraphSymbol L k)
    (terms : Fin k → ClosedSemiterm (GraphLanguage L) n) (env : Fin n → A) :
    (Semiformula.rel (L := GraphLanguage L) symbol terms).Evalb env ↔
    Tarski.Structure.rel (L := GraphLanguage L) symbol (fun i => (terms i).valb env) := Iff.rfl

def graphOutput {k : Nat} (symbol : L.Func k) (args : Fin k → A) (value : A) : Prop :=
  Tarski.Structure.rel (L := GraphLanguage L) (GraphSymbol.operation symbol) (value :> args)

omit [L.Eq] in
theorem operationTotal_eval [Nonempty A] {k : Nat} (symbol : L.Func k) :
    A↓[GraphLanguage L] ⊧ operationTotal symbol ↔ ∀ args : Fin k → A, ∃ out : A, graphOutput symbol args out := by
  simp [operationTotal,models_iff,operationAtom,graphOutput,graphSymbol_eval,Semiterm.valb,Semiterm.val]

theorem operationUnique_eval [Nonempty A] [Tarski.Structure.Eq (GraphLanguage L) A]
    {k : Nat} (symbol : L.Func k) :
    A↓[GraphLanguage L] ⊧ operationUnique symbol ↔
      ∀ (a b : A) (args : Fin k → A), graphOutput symbol args a → graphOutput symbol args b → a = b := by
  simp only [operationUnique,models_iff,Semiformula.eval_allClosure,Matrix.vecForall_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro args
  simp only [LogicalConnective.HomClass.map_imply,operationAtom,graphSymbol_eval,Semiterm.valb]
  have aArgs : (fun i : Fin (k+1) => Semiterm.val (a :> b :> args) Empty.elim
      ((.bvar 0 :> fun j => .bvar j.succ.succ) i : ClosedSemiterm (GraphLanguage L) (k+2))) = (a :> args) := by
    funext i
    cases i using Fin.cases <;> rfl
  have bArgs : (fun i : Fin (k+1) => Semiterm.val (a :> b :> args) Empty.elim
      ((.bvar 1 :> fun j => .bvar j.succ.succ) i : ClosedSemiterm (GraphLanguage L) (k+2))) = (b :> args) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [aArgs,bArgs]
  have same : Tarski.Structure.rel (L := GraphLanguage L) (GraphSymbol.relation (Language.Eq.eq (L := L)))
      (fun i : Fin 2 => Semiterm.val (a :> b :> args) Empty.elim
        (![.bvar 0,.bvar 1] i : ClosedSemiterm (GraphLanguage L) (k+2))) ↔ a=b := by
    have values : (fun i : Fin 2 => Semiterm.val (a :> b :> args) Empty.elim
        (![.bvar 0,.bvar 1] i : ClosedSemiterm (GraphLanguage L) (k+2))) = ![a,b] := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      have zero : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    rw [values]
    exact Tarski.Structure.Eq.eq (L := GraphLanguage L) a b
  exact imp_congr_right (fun _ => imp_congr_right fun _ => same)

structure HasOperationGraphs : Prop where
  total : ∀ {k : Nat} (symbol : L.Func k) (args : Fin k → A), ∃ out, graphOutput symbol args out
  unique : ∀ {k : Nat} (symbol : L.Func k) (args : Fin k → A) (a b : A),
    graphOutput symbol args a → graphOutput symbol args b → a=b

@[instance_reducible] noncomputable def restoreStructure (graphs : HasOperationGraphs (L := L) (A := A)) :
    Tarski.Structure L A where
  func {k} f args := Classical.choose (graphs.total f args)
  rel {k} r vals := Tarski.Structure.rel (L := GraphLanguage L)
    (GraphSymbol.relation r) vals

omit [L.Eq] in
theorem restoreStructure_relational (graphs : HasOperationGraphs (L := L) (A := A)) :
    @graphStructure L A (restoreStructure graphs) = (inferInstance : Tarski.Structure (GraphLanguage L) A) := by
  ext k symbol vals
  · exact symbol.elim
  · cases symbol with
    | relation r => rfl
    | @operation n f =>
      let args : Fin n → A := fun i => vals i.succ
      have witness := Classical.choose_spec (graphs.total f args)
      have represent : (vals 0 :> args) = vals := Matrix.eq_vecCons vals
      change vals 0 = Classical.choose (graphs.total f args) ↔
        Tarski.Structure.rel (L := GraphLanguage L) (GraphSymbol.operation f) vals
      have output : Tarski.Structure.rel (L := GraphLanguage L) (GraphSymbol.operation f) vals ↔
          graphOutput f args (vals 0) := by rw [graphOutput,represent]
      rw [output]
      exact ⟨fun eq => by rw [eq]; exact witness,fun h => graphs.unique f args _ _ h witness⟩

theorem restoreStructure_eq [Tarski.Structure.Eq (GraphLanguage L) A]
    (graphs : HasOperationGraphs (L := L) (A := A)) :
    letI := restoreStructure graphs
    Tarski.Structure.Eq L A := by
  letI := restoreStructure graphs
  exact ⟨fun a b => Tarski.Structure.Eq.eq (L := GraphLanguage L) a b⟩

end Semantics

section Expansion

variable {A : Type*} [original : Tarski.Structure L A]

omit [L.Eq] in
theorem graphStructure_has_operations :
    letI := graphStructure (L := L) (A := A)
    HasOperationGraphs (L := L) (A := A) := by
  letI := graphStructure (L := L) (A := A)
  exact ⟨fun f args => ⟨Tarski.Structure.func (L := L) f args, rfl⟩,
    fun _ _ _ _ first second => first.trans second.symm⟩

omit [L.Eq] in
theorem restoreStructure_graph :
    letI := graphStructure (L := L) (A := A)
    restoreStructure (graphStructure_has_operations (L := L) (A := A)) = original := by
  letI := graphStructure (L := L) (A := A)
  ext k symbol values
  · exact Classical.choose_spec ((graphStructure_has_operations (L := L) (A := A)).total symbol values)
  · rfl

end Expansion
end OpenTuring.FirstOrder.Relationalization
