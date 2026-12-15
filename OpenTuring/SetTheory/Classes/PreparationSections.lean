module
public import OpenTuring.SetTheory.Classes.PreparationColours

/-! Restrictions of ordinal classes and transport of their hosted samples.
These elementary set operations are shared by the two preparation stages. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem nonzeroOrdinals_class (closed : N.ClassComprehension) : ∃e,
    (∀x, N.square.rel e x x ↔ Ordinal N.mem x ∧ x ≠ N.empty) ∧
      N.UnboundedOrdinalClass e := by
  obtain ⟨e,reading⟩ := closed.withParameters [N.empty]
    ((Definable.ordinal (N := N) (n := 3) (i := 0) (by decide)).and
      (Definable.eq (n := 3) (i := 0) (j := 2) (by decide) (by decide)).not)
  have members (x : V) : N.square.rel e x x ↔ Ordinal N.mem x ∧ x ≠ N.empty := reading x x
  refine ⟨e,members,?_⟩
  intro beta ordinal
  have above : N.mem beta (N.succ beta) := (N.mem_succ beta beta).mpr (Or.inr rfl)
  exact ⟨N.succ beta,N.ordinal_succ ordinal,above,(members _).mpr
    ⟨N.ordinal_succ ordinal,fun same => N.empty_mem beta (same ▸ above)⟩⟩

theorem ordinalClass_above (closed : N.ClassComprehension) {e : A}
    (unbounded : N.UnboundedOrdinalClass e) {u : V} (uOrdinal : Ordinal N.mem u) :
    ∃h, (∀x, N.square.rel h x x ↔ N.square.rel e x x ∧ N.mem u x) ∧
      N.UnboundedOrdinalClass h := by
  obtain ⟨h,reading⟩ := closed.withParameters [u]
    ((Definable.atom (S := N.square) e (n := 3) (i := 0) (j := 0)
      (by decide) (by decide)).and
        (Definable.mem (N := N) (n := 3) (i := 2) (j := 0) (by decide) (by decide)))
  have members (x : V) : N.square.rel h x x ↔ N.square.rel e x x ∧ N.mem u x := reading x x
  refine ⟨h,members,?_⟩
  intro beta ordinal
  rcases N.ordinal_compare uOrdinal ordinal with before | same | after
  · obtain ⟨gamma,gammaOrdinal,above,inClass⟩ := unbounded beta ordinal
    exact ⟨gamma,gammaOrdinal,above,(members _).mpr
      ⟨inClass,gammaOrdinal.transitive beta above u before⟩⟩
  · obtain ⟨gamma,gammaOrdinal,above,inClass⟩ := unbounded beta ordinal
    exact ⟨gamma,gammaOrdinal,above,(members _).mpr ⟨inClass,same ▸ above⟩⟩
  · obtain ⟨gamma,gammaOrdinal,above,inClass⟩ := unbounded u uOrdinal
    exact ⟨gamma,gammaOrdinal,gammaOrdinal.transitive u above beta after,
      (members _).mpr ⟨inClass,above⟩⟩

theorem classSection_exists (e : A) (bound : V) :
    ∃sectionSet, ∀x, N.mem x sectionSet ↔ N.mem x bound ∧ N.square.rel e x x :=
  N.separate [] (Definable.atom (S := N.square) e (n := 2) (i := 0) (j := 0)
    (by decide) (by decide)) bound bound

theorem longHostedSamples_of_bound {host e : A} {w bound set : V}
    (samples : ∀n, N.mem n w → N.HostedSamplesBelow host e n bound)
    (included : ∀x, N.square.rel e x x → N.mem x bound → N.mem x set) :
    N.LongHostedSamples host w set := by
  intro n natural
  obtain ⟨sample,chosen,below⟩ := samples n natural
  exact ⟨sample,chosen.2.1,fun x member => included x (chosen.1 x member).2 (below x member),chosen.2.2⟩

theorem firstColour_at_last {e family : A} {n palette sample gamma f colour : V}
    (chosen : N.OrdinalSample e n sample) (gammaOrdinal : Ordinal N.mem gamma)
    (inClass : N.square.rel e gamma gamma) (above : ∀x, N.mem x sample → N.mem x gamma)
    (functions : N.FunctionFamily family) (nonzero : gamma ≠ N.empty)
    (selected : N.square.rel family gamma f)
    (actual : N.FirstColour e family n palette (N.succDomain sample gamma) colour) :
    N.FunctionColour palette f sample colour := by
  obtain ⟨prior',gamma',f',last,selected',value⟩ := actual
  have canonical : N.LastSample e n (N.succDomain sample gamma) sample gamma :=
    ⟨chosen,gammaOrdinal,inClass,above,rfl⟩
  obtain ⟨samePrior,sameGamma⟩ := last.unique N canonical
  subst prior'
  subst gamma'
  obtain ⟨_,_,_,one⟩ := functions gamma gammaOrdinal nonzero
  have same := (one f' selected').trans (one f selected).symm
  exact same ▸ value

theorem secondColour_at_last {e family q : A} {n u bound sample gamma f colour : V}
    (chosen : N.OrdinalSample e n sample) (gammaOrdinal : Ordinal N.mem gamma)
    (inClass : N.square.rel e gamma gamma) (above : ∀x, N.mem x sample → N.mem x gamma)
    (functions : N.FunctionFamily family) (nonzero : gamma ≠ N.empty)
    (selected : N.square.rel family gamma f)
    (actual : N.SecondColour e family q n u bound (N.succDomain sample gamma) colour) :
    N.AdmittedPart q u bound f sample colour := by
  obtain ⟨prior',gamma',f',last,selected',value⟩ := actual
  have canonical : N.LastSample e n (N.succDomain sample gamma) sample gamma :=
    ⟨chosen,gammaOrdinal,inClass,above,rfl⟩
  obtain ⟨samePrior,sameGamma⟩ := last.unique N canonical
  subst prior'
  subst gamma'
  obtain ⟨_,_,_,one⟩ := functions gamma gammaOrdinal nonzero
  have same := (one f' selected').trans (one f selected).symm
  exact same ▸ value

theorem admittedPart_read {q : A} {u bound f sample part table z : V}
    (reading : N.AdmittedPart q u bound f sample part) (function : N.GraphFunction f)
    (value : At N.mem f sample table) (admitted : N.square.rel q u z)
    (bounded : N.mem z bound) : N.mem z part ↔ N.mem z table := by
  rw [reading z]
  constructor
  · rintro ⟨_,_,table',value',member⟩
    exact function.unique N value' value ▸ member
  · intro member
    exact ⟨bounded,admitted,table,value,member⟩

end OpenTuring.SquareRepresentation.SquareContext
