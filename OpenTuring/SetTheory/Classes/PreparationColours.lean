module
public import OpenTuring.SetTheory.Classes.PreparationSyntax

/-! The two actual colour relations used for preparation. The first records
a partial function value, with a distinguished fallback. The second records
the admitted part of a partial function's set value inside a fixed bound.
Both relations have finite formulas with the displayed class parameters. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

def FunctionColour (palette f sample colour : V) : Prop :=
  (N.mem colour palette ∧ At N.mem f sample colour) ∨
    (colour = palette ∧ ¬∃value, N.mem value palette ∧ At N.mem f sample value)

theorem functionColour_def {d i j k l : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) (hl : l < d) :
    N.square.Definable d (fun env => N.FunctionColour (env i) (env j) (env k) (env l)) :=
  ((Definable.mem (N := N) hl hi).and (Definable.graphValue (N := N) hj hk hl)).or
    ((Definable.eq hl hi).and (Definable.ex
      ((Definable.mem (N := N) (n := d+1) (i := 0) (j := i+1) (by omega) (by omega)).and
        (Definable.graphValue (N := N) (n := d+1) (i := j+1) (j := k+1) (k := 0)
          (by omega) (by omega) (by omega)))).not)

theorem functionColour_exists (palette f sample : V) : ∃colour,
    N.mem colour (N.succDomain palette palette) ∧ N.FunctionColour palette f sample colour := by
  by_cases hasValue : ∃value, N.mem value palette ∧ At N.mem f sample value
  · obtain ⟨value,inPalette,atValue⟩ := hasValue
    exact ⟨value,(N.mem_succDomain palette palette value).mpr (Or.inl inPalette),
      Or.inl ⟨inPalette,atValue⟩⟩
  · exact ⟨palette,(N.mem_succDomain palette palette palette).mpr (Or.inr rfl),Or.inr ⟨rfl,hasValue⟩⟩

theorem functionColour_unique {palette f sample first second : V} (function : N.GraphFunction f)
    (left : N.FunctionColour palette f sample first)
    (right : N.FunctionColour palette f sample second) : first = second := by
  rcases left with ⟨inPalette,value⟩ | ⟨fallback,absent⟩
  · rcases right with ⟨_,value'⟩ | ⟨_,absent⟩
    · exact function.unique N value value'
    · exact (absent ⟨first,inPalette,value⟩).elim
  · rcases right with ⟨inPalette,value⟩ | ⟨fallback',_⟩
    · exact (absent ⟨second,inPalette,value⟩).elim
    · exact fallback.trans fallback'.symm

def FirstColour (e family : A) (n palette sample colour : V) : Prop :=
  ∃prior gamma f, N.LastSample e n sample prior gamma ∧
    N.square.rel family gamma f ∧ N.FunctionColour palette f prior colour

theorem firstColour_def (e family : A) {d i j k l : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) (hl : l < d) :
    N.square.Definable d (fun env => N.FirstColour e family (env i) (env j) (env k) (env l)) :=
  Definable.ex (Definable.ex (Definable.ex
    ((N.lastSample_def e (d := d+3) (i := i+3) (j := k+3) (k := 2) (l := 1)
      (by omega) (by omega) (by omega) (by omega)).and
        ((Definable.atom (S := N.square) family (n := d+3) (i := 1) (j := 0)
          (by omega) (by omega)).and
          (N.functionColour_def (d := d+3) (i := j+3) (j := 0) (k := 2) (l := l+3)
            (by omega) (by omega) (by omega) (by omega))))))

theorem firstColour_colouring {e family colour : A} {n palette : V}
    (nonzero : ∀x, N.square.rel e x x → x ≠ N.empty)
    (functions : N.FunctionFamily family)
    (reading : ∀sample value, N.square.rel colour sample value ↔
      N.FirstColour e family n palette sample value) :
    N.ClassColouring e colour (N.succ n) (N.succDomain palette palette) := by
  intro sample chosen
  obtain ⟨prior,gamma,last⟩ := N.ordinalSample_succ chosen
  obtain ⟨f,selected,function,one⟩ := functions gamma last.2.1 (nonzero gamma last.2.2.1)
  obtain ⟨value,inPalette,actual⟩ := N.functionColour_exists palette f prior
  refine ⟨value,inPalette,(reading sample value).mpr ⟨prior,gamma,f,last,selected,actual⟩,?_⟩
  intro other _ alternative
  obtain ⟨prior',gamma',f',last',selected',actual'⟩ := (reading sample other).mp alternative
  obtain ⟨samePrior,sameGamma⟩ := last'.unique N last
  subst prior'
  subst gamma'
  have sameFunction := one f' selected'
  subst f'
  exact N.functionColour_unique function actual' actual

def AdmittedPart (q : A) (u bound f sample part : V) : Prop :=
  ∀z, N.mem z part ↔ N.mem z bound ∧ N.square.rel q u z ∧
    ∃table, At N.mem f sample table ∧ N.mem z table

theorem admittedPart_def (q : A) {d i j k l m : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) (hl : l < d) (hm : m < d) :
    N.square.Definable d (fun env => N.AdmittedPart q (env i) (env j) (env k) (env l) (env m)) :=
  Definable.all ((Definable.mem (N := N) (n := d+1) (i := 0) (j := m+1)
    (by omega) (by omega)).iff
      ((Definable.mem (N := N) (n := d+1) (i := 0) (j := j+1) (by omega) (by omega)).and
        ((Definable.atom (S := N.square) q (n := d+1) (i := i+1) (j := 0)
          (by omega) (by omega)).and
            (Definable.ex ((Definable.graphValue (N := N) (n := d+2)
              (i := k+2) (j := l+2) (k := 0) (by omega) (by omega) (by omega)).and
                (Definable.mem (N := N) (n := d+2) (i := 1) (j := 0) (by omega) (by omega)))))))

theorem admittedPart_exists (q : A) (u bound f sample : V) :
    ∃part, N.mem part (N.power bound) ∧ N.AdmittedPart q u bound f sample part := by
  have described := (Definable.atom (S := N.square) q (n := 4) (i := 1) (j := 0)
    (by decide) (by decide)).and
      (Definable.ex ((Definable.graphValue (N := N) (n := 5) (i := 3) (j := 4) (k := 0)
        (by decide) (by decide) (by decide)).and
          (Definable.mem (N := N) (n := 5) (i := 1) (j := 0) (by decide) (by decide))))
  obtain ⟨part,contents⟩ := N.separate [f,sample] described bound u
  exact ⟨part,(N.mem_power bound part).mpr (fun z member => ((contents z).mp member).1),contents⟩

theorem admittedPart_unique {q : A} {u bound f sample first second : V}
    (left : N.AdmittedPart q u bound f sample first)
    (right : N.AdmittedPart q u bound f sample second) : first = second :=
  N.operations.extensional _ _ fun z => (left z).trans (right z).symm

def SecondColour (e family q : A) (n u bound sample colour : V) : Prop :=
  ∃prior gamma f, N.LastSample e n sample prior gamma ∧
    N.square.rel family gamma f ∧ N.AdmittedPart q u bound f prior colour

theorem secondColour_def (e family q : A) {d i j k l m : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) (hl : l < d) (hm : m < d) :
    N.square.Definable d (fun env => N.SecondColour e family q
      (env i) (env j) (env k) (env l) (env m)) :=
  Definable.ex (Definable.ex (Definable.ex
    ((N.lastSample_def e (d := d+3) (i := i+3) (j := l+3) (k := 2) (l := 1)
      (by omega) (by omega) (by omega) (by omega)).and
        ((Definable.atom (S := N.square) family (n := d+3) (i := 1) (j := 0)
          (by omega) (by omega)).and
          (N.admittedPart_def q (d := d+3) (i := j+3) (j := k+3) (k := 0) (l := 2) (m := m+3)
            (by omega) (by omega) (by omega) (by omega) (by omega))))))

theorem secondColour_colouring {e family q colour : A} {n u bound : V}
    (nonzero : ∀x, N.square.rel e x x → x ≠ N.empty)
    (functions : N.FunctionFamily family)
    (reading : ∀sample value, N.square.rel colour sample value ↔
      N.SecondColour e family q n u bound sample value) :
    N.ClassColouring e colour (N.succ n) (N.power bound) := by
  intro sample chosen
  obtain ⟨prior,gamma,last⟩ := N.ordinalSample_succ chosen
  obtain ⟨f,selected,_,one⟩ := functions gamma last.2.1 (nonzero gamma last.2.2.1)
  obtain ⟨value,inPalette,actual⟩ := N.admittedPart_exists q u bound f prior
  refine ⟨value,inPalette,(reading sample value).mpr ⟨prior,gamma,f,last,selected,actual⟩,?_⟩
  intro other _ alternative
  obtain ⟨prior',gamma',f',last',selected',actual'⟩ := (reading sample other).mp alternative
  obtain ⟨samePrior,sameGamma⟩ := last'.unique N last
  subst prior'
  subst gamma'
  have sameFunction := one f' selected'
  subst f'
  exact N.admittedPart_unique actual' actual

end OpenTuring.SquareRepresentation.SquareContext
