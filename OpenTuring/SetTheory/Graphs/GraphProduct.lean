module
public import OpenTuring.SetTheory.Graphs.GraphUpdates
public import OpenTuring.Logic.History

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations OpenTuring.Logic.FirstOrder
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

noncomputable def configurationCode (c : Internal.Configuration V) : V :=
  N.orderedPair c.state (N.orderedPair c.left c.right)

theorem configurationCode_injective {a b : Internal.Configuration V}
    (same : N.configurationCode a = N.configurationCode b) : a = b := by
  obtain ⟨hq,ht⟩ := N.orderedPair_inj same
  obtain ⟨hl,hr⟩ := N.orderedPair_inj ht
  cases a
  cases b
  congr 1 <;> assumption

/-- The pointwise product of two internal function graphs. The construction
uses Replacement and the model's ordered pairs, with no selection function. -/
theorem pair_functions {f g domain : V}
    (hf : OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem f domain) (hg : OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem g domain) :
    ∃ k, OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem k domain ∧ ∀ i z,
      OpenTuring.SetTheory.Arithmetic.At N.mem k i z ↔ ∃ x y,
        OpenTuring.SetTheory.Arithmetic.At N.mem f i x ∧ OpenTuring.SetTheory.Arithmetic.At N.mem g i y ∧ z = N.orderedPair x y := by
  let R := fun s : Nat → V => ∃ x y,
    OpenTuring.SetTheory.Arithmetic.At N.mem (s 2) (s 0) x ∧ OpenTuring.SetTheory.Arithmetic.At N.mem (s 3) (s 0) y ∧
      OpenTuring.SetTheory.Arithmetic.OrderedPair N.mem x y (s 1)
  have described : N.square.Definable 4 R :=
    Definable.ex (Definable.ex
      ((Definable.graphValue (N := N) (n := 6) (i := 4) (j := 2) (k := 1)
        (by decide) (by decide) (by decide)).and
      ((Definable.graphValue (N := N) (n := 6) (i := 5) (j := 2) (k := 0)
        (by decide) (by decide) (by decide)).and
      (Definable.orderedPair (N := N) (n := 6) (i := 1) (j := 0) (k := 3)
        (by decide) (by decide) (by decide)))))
  have unique : ∀ i a b, R (parameterEnv [f,g] i a) → R (parameterEnv [f,g] i b) → a = b := by
    rintro i a b ⟨x,y,fx,gy,pa⟩ ⟨x',y',fx',gy',pb⟩
    rw [N.orderedPair_iff] at pa pb
    change a = N.orderedPair x y at pa
    change b = N.orderedPair x' y' at pb
    rw [pa,pb,N.at_unique hf fx fx',N.at_unique hg gy gy']
  have total : ∀ i, N.mem i domain → ∃ z, R (parameterEnv [f,g] i z) := by
    intro i hi
    obtain ⟨x,fx,_⟩ := hf.1 i hi
    obtain ⟨y,gy,_⟩ := hg.1 i hi
    exact ⟨N.orderedPair x y,x,y,fx,gy,N.orderedPair_intro x y⟩
  obtain ⟨k,hk,lookup⟩ := N.functionOf [f,g] described unique domain total
  refine ⟨k,hk,fun i z => (lookup i z).trans ?_⟩
  constructor
  · rintro ⟨_,x,y,fx,gy,pair⟩
    exact ⟨x,y,fx,gy,(N.orderedPair_iff x y z).mp pair⟩
  · rintro ⟨x,y,fx,gy,eq⟩
    exact ⟨SetRecursion.at_domain hf fx,x,y,fx,gy,(N.orderedPair_iff x y z).mpr eq⟩

/-- Pack three coordinate graphs into one graph of nested ordered pairs. -/
theorem triple_functions {f g h domain : V}
    (hf : OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem f domain) (hg : OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem g domain)
    (hh : OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem h domain) :
    ∃ k, OpenTuring.SetTheory.Arithmetic.FunctionOn N.mem k domain ∧ ∀ i z,
      OpenTuring.SetTheory.Arithmetic.At N.mem k i z ↔ ∃ x y w,
        OpenTuring.SetTheory.Arithmetic.At N.mem f i x ∧ OpenTuring.SetTheory.Arithmetic.At N.mem g i y ∧ OpenTuring.SetTheory.Arithmetic.At N.mem h i w ∧
          z = N.orderedPair x (N.orderedPair y w) := by
  obtain ⟨gh,hgh,inner⟩ := N.pair_functions hg hh
  obtain ⟨k,hk,outer⟩ := N.pair_functions hf hgh
  refine ⟨k,hk,fun i z => (outer i z).trans ?_⟩
  constructor
  · rintro ⟨x,t,fx,ht,eq⟩
    obtain ⟨y,w,gy,hw,shape⟩ := (inner i t).mp ht
    exact ⟨x,y,w,fx,gy,hw,shape ▸ eq⟩
  · rintro ⟨x,y,w,fx,gy,hw,eq⟩
    exact ⟨x,N.orderedPair y w,fx,(inner i _).mpr ⟨y,w,gy,hw,rfl⟩,eq⟩

end OpenTuring.SquareRepresentation.SquareContext
