module
public import I0_387.Arithmetic.Alias
public import I0_387.Arithmetic.Extra

@[expose] public section

/-! Reuse any polymorphic finite-runtime lemma at an observational alias.
Only its entry label is adjoined, so the arithmetic invariant stays finite. -/
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program successors)
open I0_387Native.Physical I0_387.Source
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private def adjoin (p : Program Nat Nat) (nodes : List (Nat × Nat)) (key : Nat) :=
  nodes ++ (nodes.filter fun n => p n.1 == p key).map fun n => (key,n.2)

private theorem mem_adjoin {p nodes key a c} :
    (a,c) ∈ adjoin p nodes key ↔
      (a,c) ∈ nodes ∨ a = key ∧ ∃ b, (b,c) ∈ nodes ∧ p b = p key := by
  simp only [adjoin,List.mem_append,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro (h | ⟨⟨b,d⟩,⟨inside,eq⟩,same⟩)
    · exact Or.inl h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact Or.inr ⟨rfl,b,inside,eq⟩
  · rintro (h | ⟨rfl,b,inside,eq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(b,c),⟨inside,eq⟩,rfl⟩

private theorem adjoin_closed {p q nodes key}
    (closed : StepClosed p q (fun n => n ∈ nodes)) :
    StepClosed p q (fun n => n ∈ adjoin p nodes key) := by
  rintro ⟨a,c⟩ member op row live
  have helper {b} (original : (b,c) ∈ nodes) (same : p b = p a) :
      ∃ next, successors p q (a,c) = some next ∧ ∀ y ∈ next, y ∈ adjoin p nodes key := by
    obtain ⟨next,ok,inside⟩ := closed (b,c) original op (same.trans row) live
    have matchRows : successors p q (a,c) = successors p q (b,c) := by
      simp only [successors,show p a = p b from same.symm]
    exact ⟨next,matchRows.trans ok,fun y hy => mem_adjoin.mpr (Or.inl (inside y hy))⟩
  rcases mem_adjoin.mp member with original | ⟨rfl,b,original,same⟩
  · exact helper original rfl
  · exact helper original same

/-- An already proved macro can be used at any address with the same
observable command, without repeating its internal loop proof. -/
theorem Seen.transfer_proof {p nodes start a b} {s t : Store V}
    (here : Seen p nodes start a s)
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    (run : ∀ enlarged : List (Nat × Nat),
      StepClosed p I0_387.physicalStep (fun n => n ∈ enlarged) →
      At enlarged start a s → At enlarged start b t) : Seen p nodes start b t := by
  obtain ⟨d,same,c,inside,actual⟩ := here
  have initial : At (adjoin p nodes a) start a s :=
    ⟨c,mem_adjoin.mpr (Or.inr ⟨rfl,d,inside,same⟩),actual⟩
  obtain ⟨out,member,finish⟩ := run _ (adjoin_closed closed) initial
  rcases mem_adjoin.mp member with original | ⟨eq,e,original,observed⟩
  · exact ⟨b,rfl,out,original,finish⟩
  · exact ⟨e,eq.symm ▸ observed,out,original,finish⟩

attribute [local irreducible] At Seen snapshot Named.code SymbolicCodes.modelOps revised choice

theorem Seen.extra {nodes : List (Nat × Nat)}
    (closed : StepClosed I0_387.SourceControl.sourceStep I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} (baseStore : Store V) (bottom : V × V) (tail : List V)
    (here : Seen I0_387.SourceControl.sourceStep nodes begin I0_387.SourceControl.extraEntry
      (snapshot baseStore bottom ⟨0,0,0,tail⟩)) :
    Seen I0_387.SourceControl.sourceStep nodes begin 16
      (snapshot baseStore bottom ⟨0,0,0,
        revised.rank.code SymbolicCodes.modelOps :: choice.code SymbolicCodes.modelOps :: tail⟩) := by
  apply here.transfer_proof closed
  intro enlarged valid initial
  exact initial.extra valid baseStore bottom tail

end I0_387Native.Program
