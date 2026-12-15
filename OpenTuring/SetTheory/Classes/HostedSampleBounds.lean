module
public import OpenTuring.SetTheory.Classes.HostedSampleSyntax

/-! One ordinal bound accommodates host-contained samples of every internal
finite length from an unbounded class. The induction has just two fixed class
parameters. Replacement collects least bounds over the model's omega set. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem hostedSamples_exists {host e : A} (closed : N.OrdinalClosedClass host)
    (unbounded : N.UnboundedOrdinalClass e) {w : V} (omega : Omega N.mem w) :
    ∀n, N.mem n w → ∃sample, N.HostedOrdinalSample host e n sample := by
  have described := Definable.ex (N.hostedOrdinalSample_def host e (d := 3) (i := 1) (j := 0)
    (by decide) (by decide))
  apply N.omega_induction omega [] described N.empty
  · exact ⟨N.empty,N.hostedOrdinalSample_empty closed e⟩
  · intro n _ previous
    obtain ⟨sample,chosen⟩ := previous
    obtain ⟨bound,ordinal,bounds⟩ := N.ordinalMembers_bounded chosen.1
    obtain ⟨gamma,gammaOrdinal,beyond,inClass⟩ := unbounded bound ordinal
    exact ⟨N.succDomain sample gamma,N.hostedOrdinalSample_append closed chosen gammaOrdinal inClass
      (fun x member => gammaOrdinal.transitive bound beyond x (bounds x member))⟩

theorem leastSampleBound_exists {host e : A} {n : V}
    (someSample : ∃sample, N.HostedOrdinalSample host e n sample) :
    ∃bound, N.LeastSampleBound host e n bound := by
  obtain ⟨sample,chosen⟩ := someSample
  obtain ⟨bound,ordinal,bounds⟩ := N.ordinalMembers_bounded chosen.1
  obtain ⟨least,leastOrdinal,property,minimal⟩ := N.least_definable_ordinal [] n
    (N.hostedSamplesBelow_def host e (d := 2) (i := 1) (j := 0) (by decide) (by decide))
    ⟨bound,ordinal,sample,chosen,bounds⟩
  exact ⟨least,leastOrdinal,property,minimal⟩

/-- The bound and every sample are objects of the same model. The samples
and the graphs witnessing their order type belong to the supplied closed
class, even when the requested finite length is externally nonstandard. -/
theorem hostedSamples_common_bound {host e : A} (closed : N.OrdinalClosedClass host)
    (unbounded : N.UnboundedOrdinalClass e) {w : V} (omega : Omega N.mem w) :
    ∃bound, Ordinal N.mem bound ∧ ∀n, N.mem n w → N.HostedSamplesBelow host e n bound := by
  obtain ⟨bounds,contents⟩ := N.image []
    (N.leastSampleBound_def host e (d := 2) (i := 0) (j := 1) (by decide) (by decide))
    (fun _ _ _ => N.leastSampleBound_unique) w
  let height := N.operations.unionSet.union bounds
  have heightOrdinal : Ordinal N.mem height := N.ordinal_union bounds fun beta member => by
    obtain ⟨_,_,property⟩ := (contents beta).mp member
    exact property.1
  refine ⟨N.succ height,N.ordinal_succ heightOrdinal,?_⟩
  intro n natural
  obtain ⟨beta,property⟩ := N.leastSampleBound_exists (N.hostedSamples_exists closed unbounded omega n natural)
  have inBounds := (contents beta).mpr ⟨n,natural,property⟩
  obtain ⟨sample,chosen,below⟩ := property.2.1
  refine ⟨sample,chosen,?_⟩
  intro x member
  exact (N.mem_succ height x).mpr
    (Or.inl ((N.operations.unionSet.mem_union bounds x).mpr ⟨beta,inBounds,below x member⟩))

end OpenTuring.SquareRepresentation.SquareContext
