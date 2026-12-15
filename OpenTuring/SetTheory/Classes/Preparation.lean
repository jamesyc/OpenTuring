module
public import OpenTuring.SetTheory.Classes.PreparationTwoStages
public import OpenTuring.SetTheory.Classes.PreparationDefinability
public import OpenTuring.SetTheory.Classes.PairSelection

/-! Uniform preparation from a class partition property. The contradiction
uses the least failing pair in a host order with actual internally ranked
predecessor sets. Class comprehension only represents the resulting unique
selection; no class choice or class recursion is assumed. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

def BadPreparation (host q : A) (w n palette delta code : V) : Prop :=
  ∃f table, OrderedPair N.mem f table code ∧ N.square.rel host f f ∧ N.GraphFunction f ∧
    N.square.rel host table table ∧ N.GraphFunction table ∧
      ¬N.GoodPreparation host q w n palette delta f table

theorem badPreparation_def (host q : A) {d iw inum ip idelta ic : Nat}
    (hw : iw < d) (hn : inum < d) (hp : ip < d) (hd : idelta < d) (hc : ic < d) :
    N.square.Definable d (fun env => N.BadPreparation host q (env iw) (env inum) (env ip)
      (env idelta) (env ic)) :=
  Definable.ex (Definable.ex
    ((Definable.orderedPair (N := N) (n := d+2) (i := 1) (j := 0) (k := ic+2)
      (by omega) (by omega) (by omega)).and
        ((Definable.atom (S := N.square) host (n := d+2) (i := 1) (j := 1)
          (by omega) (by omega)).and
            ((N.graphFunction_def (d := d+2) (i := 1) (by omega)).and
              ((Definable.atom (S := N.square) host (n := d+2) (i := 0) (j := 0)
                (by omega) (by omega)).and
                  ((N.graphFunction_def (d := d+2) (i := 0) (by omega)).and
                    (N.goodPreparation_def host q (d := d+2) (iw := iw+2) (inum := inum+2)
                      (ip := ip+2) (idelta := idelta+2) (ifn := 1) (it := 0)
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).not))))))

/-- One nonzero ordinal works for all host function pairs. The resulting
sets may use the surrounding class parameters and need not lie in the host.
The finite samples and their enumerating graphs do lie in the host. -/
theorem preparation (closed : N.ClassComprehension) {host before q : A}
    (hostClosed : N.OrdinalClosedClass host) (order : N.ClassWellOrder host before)
    {w n palette : V} (omega : Omega N.mem w) (partition : N.PartitionProperty (N.succ n))
    (bounded : ∀u, Ordinal N.mem u → ∃bound, ∀z, N.square.rel q u z → N.mem z bound) :
    ∃delta, Ordinal N.mem delta ∧ delta ≠ N.empty ∧
      ∀f table, N.square.rel host f f → N.GraphFunction f →
        N.square.rel host table table → N.GraphFunction table →
          N.GoodPreparation host q w n palette delta f table := by
  classical
  apply Classical.byContradiction
  intro failure
  have failing (delta : V) (ordinal : Ordinal N.mem delta) (nonzero : delta ≠ N.empty) :
      ∃f table, N.square.rel host f f ∧ N.GraphFunction f ∧
        N.square.rel host table table ∧ N.GraphFunction table ∧
          ¬N.GoodPreparation host q w n palette delta f table := by
    have absent : ¬∀f table, N.square.rel host f f → N.GraphFunction f →
        N.square.rel host table table → N.GraphFunction table →
          N.GoodPreparation host q w n palette delta f table :=
      fun works => failure ⟨delta,ordinal,nonzero,works⟩
    simp only [Classical.not_forall] at absent
    obtain ⟨f,table,inHost,function,tableInHost,tableFunction,notGood⟩ := absent
    exact ⟨f,table,inHost,function,tableInHost,tableFunction,notGood⟩
  obtain ⟨bad,badReading⟩ := closed.withParameters [w,n,palette]
    (N.badPreparation_def host q (d := 5) (iw := 2) (inum := 3) (ip := 4) (idelta := 0) (ic := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide))
  change ∀delta code, N.square.rel bad delta code ↔ N.BadPreparation host q w n palette delta code at badReading
  obtain ⟨selection,selectionReading⟩ := N.leastClassSelection closed host before bad
  have selectionExists (delta : V) (ordinal : Ordinal N.mem delta) (nonzero : delta ≠ N.empty) :
      ∃code, N.square.rel selection delta code := by
    obtain ⟨f,table,inHost,function,tableInHost,tableFunction,absent⟩ := failing delta ordinal nonzero
    obtain ⟨code,least⟩ := N.leastClassValue_exists order delta
      ⟨N.orderedPair f table,hostClosed.orderedPair inHost tableInHost,
        (badReading _ _).mpr ⟨f,table,N.orderedPair_intro f table,inHost,function,tableInHost,tableFunction,absent⟩⟩
    exact ⟨code,(selectionReading _ _).mpr least⟩
  have selectionUnique (delta a b : V) (first : N.square.rel selection delta a)
      (second : N.square.rel selection delta b) : a = b :=
    N.leastClassValue_unique order ((selectionReading _ _).mp first) ((selectionReading _ _).mp second)
  obtain ⟨familyF,familyI,firstReading,secondReading⟩ := N.pairSelection_components closed selection
  have functionsF : N.FunctionFamily familyF := by
    intro delta ordinal nonzero
    obtain ⟨code,chosen⟩ := selectionExists delta ordinal nonzero
    obtain ⟨f,table,pair,_,function,_,_,_⟩ := (badReading delta code).mp
      ((selectionReading delta code).mp chosen).2.1
    have selected : N.SelectedFirst selection delta f := ⟨table,code,pair,chosen⟩
    exact ⟨f,(firstReading _ _).mpr selected,function,fun other otherSelected =>
      N.selectedFirst_unique (selectionUnique delta) ((firstReading _ _).mp otherSelected) selected⟩
  have functionsI : N.FunctionFamily familyI := by
    intro delta ordinal nonzero
    obtain ⟨code,chosen⟩ := selectionExists delta ordinal nonzero
    obtain ⟨f,table,pair,_,_,_,function,_⟩ := (badReading delta code).mp
      ((selectionReading delta code).mp chosen).2.1
    have selected : N.SelectedSecond selection delta table := ⟨f,code,pair,chosen⟩
    exact ⟨table,(secondReading _ _).mpr selected,function,fun other otherSelected =>
      N.selectedSecond_unique (selectionUnique delta) ((secondReading _ _).mp otherSelected) selected⟩
  obtain ⟨delta,f,table,ordinal,nonzero,first,second,works⟩ := N.preparation_two_stages closed
    hostClosed omega partition bounded functionsF functionsI
  obtain ⟨code,chosen⟩ := selectionExists delta ordinal nonzero
  obtain ⟨f',table',pair,_,_,_,_,absent⟩ := (badReading delta code).mp
    ((selectionReading delta code).mp chosen).2.1
  have sameF := N.selectedFirst_unique (selectionUnique delta) ((firstReading _ _).mp first)
    ⟨table',code,pair,chosen⟩
  have sameI := N.selectedSecond_unique (selectionUnique delta) ((secondReading _ _).mp second)
    ⟨f',code,pair,chosen⟩
  exact absent (sameF ▸ sameI ▸ works)

end OpenTuring.SquareRepresentation.SquareContext
