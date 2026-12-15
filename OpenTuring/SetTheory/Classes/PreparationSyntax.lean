module
public import OpenTuring.SetTheory.Classes.HostedSampleBounds

/-! Set-sized witnesses for two successive class homogenizations.
All lengths, function graphs, samples, and bounds are objects of the
membership structure. No predicate here quantifies over represented classes.
-/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

def GraphFunction (f : V) : Prop := ∃domain, FunctionOn N.mem f domain

theorem graphFunction_def {d i : Nat} (hi : i < d) :
    N.square.Definable d (fun env => N.GraphFunction (env i)) :=
  Definable.ex (Definable.functionOn (N := N) (n := d+1) (i := i+1) (j := 0)
    (by omega) (by omega))

theorem GraphFunction.unique {f : V} (function : N.GraphFunction f)
    {x y z : V} (first : At N.mem f x y) (second : At N.mem f x z) : y = z := by
  obtain ⟨domain,onDomain⟩ := function
  obtain ⟨value,_,unique⟩ := onDomain.1 x (SetRecursion.at_domain onDomain first)
  exact (unique y first).trans (unique z second).symm

def LastSample (e : A) (n sample prior gamma : V) : Prop :=
  N.OrdinalSample e n prior ∧ Ordinal N.mem gamma ∧ N.square.rel e gamma gamma ∧
    (∀x, N.mem x prior → N.mem x gamma) ∧ sample = N.succDomain prior gamma

theorem lastSample_def (e : A) {d i j k l : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) (hl : l < d) :
    N.square.Definable d (fun env => N.LastSample e (env i) (env j) (env k) (env l)) :=
  (N.ordinalSample_def e hi hk).and ((Definable.ordinal (N := N) hl).and
    ((Definable.atom (S := N.square) e hl hl).and
      ((Definable.boundedAll hk _ (Definable.mem (N := N) (n := d+1)
        (i := 0) (j := l+1) (by omega) (by omega))).and
        (Definable.adjoin (N := N) hk hl hj))))

theorem LastSample.unique {e : A} {n sample prior gamma prior' gamma' : V}
    (first : N.LastSample e n sample prior gamma)
    (second : N.LastSample e n sample prior' gamma') : prior = prior' ∧ gamma = gamma' := by
  have firstLast : N.mem gamma sample := first.2.2.2.2 ▸
    (N.mem_succDomain prior gamma gamma).mpr (Or.inr rfl)
  have secondLast : N.mem gamma' sample := second.2.2.2.2 ▸
    (N.mem_succDomain prior' gamma' gamma').mpr (Or.inr rfl)
  have sameLast : gamma = gamma' := by
    rcases N.ordinal_compare first.2.1 second.2.1 with below | same | above
    · have inFirst := (N.mem_succDomain prior gamma gamma').mp (first.2.2.2.2 ▸ secondLast)
      rcases inFirst with inside | same
      · exact (first.2.1.not_mem_self
          (first.2.1.transitive gamma' (first.2.2.2.1 gamma' inside) gamma below)).elim
      · exact same.symm
    · exact same
    · have inSecond := (N.mem_succDomain prior' gamma' gamma).mp (second.2.2.2.2 ▸ firstLast)
      rcases inSecond with inside | same
      · exact (second.2.1.not_mem_self
          (second.2.1.transitive gamma (second.2.2.2.1 gamma inside) gamma' above)).elim
      · exact same
  subst gamma'
  refine ⟨N.operations.extensional _ _ fun x => ?_,rfl⟩
  change N.mem x prior ↔ N.mem x prior'
  constructor
  · intro member
    have inSample : N.mem x sample := first.2.2.2.2 ▸
      (N.mem_succDomain prior gamma x).mpr (Or.inl member)
    rcases (N.mem_succDomain prior' gamma x).mp (second.2.2.2.2 ▸ inSample) with inside | same
    · exact inside
    · exact (first.2.1.not_mem_self (same ▸ first.2.2.2.1 x member)).elim
  · intro member
    have inSample : N.mem x sample := second.2.2.2.2 ▸
      (N.mem_succDomain prior' gamma x).mpr (Or.inl member)
    rcases (N.mem_succDomain prior gamma x).mp (first.2.2.2.2 ▸ inSample) with inside | same
    · exact inside
    · exact (first.2.1.not_mem_self (same ▸ second.2.2.2.1 x member)).elim

def FunctionFamily (family : A) : Prop :=
  ∀delta, Ordinal N.mem delta → delta ≠ N.empty → ∃f,
    N.square.rel family delta f ∧ N.GraphFunction f ∧
      ∀other, N.square.rel family delta other → other = f

def LongHostedSamples (host : A) (w set : V) : Prop :=
  ∀n, N.mem n w → ∃sample,
    N.square.rel host sample sample ∧ Subset N.mem sample set ∧
      ∃graph, N.square.rel host graph graph ∧ N.OrderTypeWitness N.mem sample n graph

def FiniteHomogeneity (n palette f set : V) : Prop :=
  ∀sample sample' colour colour',
    Subset N.mem sample set → N.OrderType N.mem sample n →
      Subset N.mem sample' set → N.OrderType N.mem sample' n →
        At N.mem f sample colour → N.mem colour palette →
          At N.mem f sample' colour' → N.mem colour' palette → colour = colour'

def AdmittedHomogeneity (q : A) (n u f set : V) : Prop :=
  ∀sample sample' table table',
    Subset N.mem sample set → N.OrderType N.mem sample n →
      Subset N.mem sample' set → N.OrderType N.mem sample' n →
        At N.mem f sample table → At N.mem f sample' table' →
          ∀z, N.square.rel q u z → (N.mem z table ↔ N.mem z table')

def PreparationWitness (host q : A) (w n palette delta f table s₁ s₂ u₀ : V) : Prop :=
  Subset N.mem s₁ delta ∧
    (∀x, N.mem x s₁ → Ordinal N.mem x ∧ x ≠ N.empty) ∧
      N.mem u₀ s₁ ∧ N.LongHostedSamples host w (N.inter s₁ u₀) ∧
        N.FiniteHomogeneity n palette f s₁ ∧
          (∀x, N.mem x s₂ → N.mem x s₁ ∧ N.mem u₀ x) ∧
            N.LongHostedSamples host w s₂ ∧ N.AdmittedHomogeneity q n u₀ table s₂

def GoodPreparation (host q : A) (w n palette delta f table : V) : Prop :=
  ∃s₁ s₂ u₀, N.PreparationWitness host q w n palette delta f table s₁ s₂ u₀

end OpenTuring.SquareRepresentation.SquareContext
