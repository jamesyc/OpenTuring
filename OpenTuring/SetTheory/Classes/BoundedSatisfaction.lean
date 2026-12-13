module
public import OpenTuring.SetTheory.Graphs.EmbeddingGraphs

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.Internal

open OpenTuring.SetTheory.Arithmetic

variable {V : Type v} (E : V → V → Prop)

/-- The truth of one row, with a well-typed finite assignment, in the
membership structure of the given set. -/
def SatisfiesAt (arity count rows stage i env : V) : Prop :=
  ∃ sat, TruthSet E arity count rows stage sat ∧ At E sat i env

def ElementaryIncluded (w small large : V) : Prop :=
  (∀ x, E x small → E x large) ∧ ∀ arity count rows, SyntaxCode E w arity count rows →
    ∀ i, E i count → ∀ env, FunctionInto E env arity small →
      (SatisfiesAt E arity count rows small i env ↔ SatisfiesAt E arity count rows large i env)

end OpenTuring.Logic.FirstOrder.Internal

namespace OpenTuring.Logic.Membership.UncheckedSetFormula

def satisfiesAt (arity count rows stage i env : Nat) : UncheckedSetFormula :=
  someSet fun sat => both (truthSet arity count rows stage sat) (graphValue sat i env)

def elementaryIncluded (w small large : Nat) : UncheckedSetFormula :=
  both (subset small large) (every fun arity => every fun count => every fun rows =>
    implies (syntaxCode w arity count rows) (eachIn count fun i => every fun env =>
      implies (functionInto env arity small)
        (iff (satisfiesAt arity count rows small i env) (satisfiesAt arity count rows large i env))))

variable {V : Type v} {E : V → V → Prop} {d : Nat} {env : Nat → V} {default : V}

theorem holds_satisfiesAt {a c r s i e : Nat}
    (ha : a < d) (hc : c < d) (hr : r < d) (hs : s < d) (hi : i < d) (he : e < d) :
    holds E (satisfiesAt a c r s i e) d env default ↔
      OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt E (env a) (env c) (env r) (env s) (env i) (env e) := by
  simp (disch := omega) only [satisfiesAt, holds_someSet, holds_both, holds_graphValue, holds_truthSet,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt]

theorem holds_elementaryIncluded {w a b : Nat} (hw : w < d) (ha : a < d) (hb : b < d) :
    holds E (elementaryIncluded w a b) d env default ↔ OpenTuring.Logic.FirstOrder.Internal.ElementaryIncluded E (env w) (env a) (env b) := by
  simp (disch := omega) only [elementaryIncluded, holds_both, holds_subset, holds_every, holds_implies,
    holds_syntaxCode, holds_eachIn, holds_functionInto, holds_iff, holds_satisfiesAt,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, OpenTuring.Logic.FirstOrder.Internal.ElementaryIncluded]

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.SquareRepresentation.NamedModel

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder SetContextWithChoice

variable {A : Type u} {V : Type v} {M : Algebra A} (N : NamedModel M V)

theorem truth_value_unique {w a c r stage left right : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w)
    (code : OpenTuring.Logic.FirstOrder.Internal.SyntaxCode N.mem w a c r)
    (first : OpenTuring.Logic.FirstOrder.Internal.TruthSet N.mem a c r stage left) (second : OpenTuring.Logic.FirstOrder.Internal.TruthSet N.mem a c r stage right) :
    ∀ i, N.mem i c → ∀ env, OpenTuring.Logic.FirstOrder.Internal.FunctionInto N.mem env a stage →
      (OpenTuring.SetTheory.Arithmetic.At N.mem left i env ↔ OpenTuring.SetTheory.Arithmetic.At N.mem right i env) :=
  N.toSquareContext.truth_value_unique omega code first second

theorem satisfiesAt_iff_table {w a c r stage sat i env : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w)
    (code : OpenTuring.Logic.FirstOrder.Internal.SyntaxCode N.mem w a c r) (table : OpenTuring.Logic.FirstOrder.Internal.TruthSet N.mem a c r stage sat)
    (hi : N.mem i c) (typed : OpenTuring.Logic.FirstOrder.Internal.FunctionInto N.mem env a stage) :
    OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.mem a c r stage i env ↔ OpenTuring.SetTheory.Arithmetic.At N.mem sat i env :=
  ⟨fun ⟨_t, tv, atT⟩ => (N.truth_value_unique omega code tv table i hi env typed).mp atT,
    fun evidence => ⟨sat,table,evidence⟩⟩

theorem absolute_satisfiesAt {w : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w) (hW : N.square.activePoint w)
    (a c r s i env : N.Active) (code : OpenTuring.Logic.FirstOrder.Internal.SyntaxCode N.mem w a.val c.val r.val)
    (hi : N.mem i.val c.val) (typed : OpenTuring.Logic.FirstOrder.Internal.FunctionInto N.mem env.val a.val s.val) :
    OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.localMem a c r s i env ↔
      OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.mem a.val c.val r.val s.val i.val env.val := by
  constructor
  · rintro ⟨table, rules, value⟩
    exact ⟨table.val, (N.absolute_truthSet _ _ _ _ _).mp rules, (N.absolute_at _ _ _).mp value⟩
  · intro h
    obtain ⟨sat, act, rules⟩ := N.active_truthSet_exists omega hW s.property code
    let table : N.Active := ⟨sat,act⟩
    have holdsAt := (N.satisfiesAt_iff_table omega code rules hi typed).mp h
    exact ⟨table, (N.absolute_truthSet _ _ _ _ _).mpr rules, (N.absolute_at table i env).mpr holdsAt⟩

theorem preserves_satisfiesAt {w : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w) (hW : N.square.activePoint w)
    (a c r s i env : N.Active) (code : OpenTuring.Logic.FirstOrder.Internal.SyntaxCode N.mem w a.val c.val r.val)
    (hi : N.mem i.val c.val) (typed : OpenTuring.Logic.FirstOrder.Internal.FunctionInto N.mem env.val a.val s.val) :
    OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.mem a.val c.val r.val s.val i.val env.val ↔
      OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.mem a.val c.val r.val (N.embedding s).val i.val (N.embedding env).val := by
  have aFixed := N.fixes_natural omega hW a code.1
  have cFixed := N.fixes_natural omega hW c code.2.1
  have rFixed := N.fixes_syntax_rows omega hW a c r code
  have iFixed := N.fixes_natural omega hW i ((N.omega_ordinal omega).transitive c.val code.2.1 i.val hi)
  have typedImage := (N.preserves_functionInto env a s).mp typed
  rw [aFixed] at typedImage
  let assignment : Nat → N.Active := fun k => match k with
    | 0 => a
    | 1 => c
    | 2 => r
    | 3 => s
    | 4 => i
    | _ => env
  let formula := UncheckedSetFormula.satisfiesAt 0 1 2 3 4 5
  have scope : UncheckedSetFormula.Scoped 6 (UncheckedSetFormula.satisfiesAt 0 1 2 3 4 5) :=
    (checkBound_sound _ _).mp (by decide +kernel)
  have readOriginal : UncheckedSetFormula.holds N.localMem formula 6 assignment a ↔
      OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.localMem a c r s i env :=
    UncheckedSetFormula.holds_satisfiesAt (a := 0) (c := 1) (r := 2) (s := 3) (i := 4) (e := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have readMapped : UncheckedSetFormula.holds N.localMem formula 6 (N.embedding ∘ assignment) (N.embedding a) ↔
      OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.localMem (N.embedding a) (N.embedding c) (N.embedding r)
        (N.embedding s) (N.embedding i) (N.embedding env) :=
    UncheckedSetFormula.holds_satisfiesAt (env := N.embedding ∘ assignment) (default := N.embedding a)
      (a := 0) (c := 1) (r := 2) (s := 3) (i := 4) (e := 5) (d := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have codeFixed :
      OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.localMem (N.embedding a) (N.embedding c) (N.embedding r)
        (N.embedding s) (N.embedding i) (N.embedding env) ↔
      OpenTuring.Logic.FirstOrder.Internal.SatisfiesAt N.localMem a c r (N.embedding s) i (N.embedding env) := by
    rw [aFixed, cFixed, rFixed, iFixed]
  have whole := readOriginal.symm.trans ((N.preserves_builder formula 6 scope assignment a).trans
    (readMapped.trans codeFixed))
  exact (N.absolute_satisfiesAt omega hW a c r s i env code hi typed).symm.trans
    (whole.trans (N.absolute_satisfiesAt omega hW a c r (N.embedding s) i (N.embedding env) code hi typedImage))

end OpenTuring.SquareRepresentation.NamedModel
