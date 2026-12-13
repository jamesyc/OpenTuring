module
public import I0_387.Arithmetic.AXReturn
public import I0_387.Arithmetic.SeenTransfer

@[expose] public section

/-! Register-bank versions of the two exact formula-construction bodies. -/
namespace I0_387Native.Program
open I0_387 I0_387.Source I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem pack_code (bottom : V × V) (xs : List V) :
    cantor (pack bottom xs).1 (pack bottom xs).2 = xs.foldr cantor (cantor bottom.1 bottom.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [pack,List.foldr_cons] using congrArg (cantor x) ih

private theorem pack_cons (bottom : V × V) (x : V) (xs : List V) :
    pack bottom (x::xs) = (x,xs.foldr cantor (cantor bottom.1 bottom.2)) := by
  simp only [pack,pack_code]

attribute [local irreducible] At Seen snapshot bank Named.code SymbolicCodes.modelOps revised choice
  AX.newBundle AX.factors AX.reorder AX.heads axConstructors

theorem Seen.extra_bank {nodes : List (Nat × Nat)}
    (closed : StepClosed SourceControl.sourceStep physicalStep (fun n => n ∈ nodes))
    {begin : V} (baseStore : Store V) (top stack : V)
    (here : Seen SourceControl.sourceStep nodes begin SourceControl.extraEntry
      (bank baseStore top stack 0 0 0)) :
    Seen SourceControl.sourceStep nodes begin 16
      (bank baseStore (revised.rank.code SymbolicCodes.modelOps)
        (cantor (choice.code SymbolicCodes.modelOps) (cantor top stack)) 0 0 0) := by
  have initial : Seen SourceControl.sourceStep nodes begin SourceControl.extraEntry
      (snapshot baseStore (top,stack) ⟨0,0,0,[]⟩) := by
    simpa only [snapshot,pack] using here
  simpa only [snapshot,pack] using initial.extra closed baseStore (top,stack) []

theorem Seen.ax_bank {nodes : List (Nat × Nat)}
    (closed : StepClosed SourceControl.sourceStep physicalStep (fun n => n ∈ nodes))
    {begin : V} (baseStore : Store V) (a b c x suffix : V)
    (here : Seen SourceControl.sourceStep nodes begin Source.AXSites.entry
      (bank baseStore x (cantor c suffix) a b c)) :
    Seen SourceControl.sourceStep nodes begin Source.AXSites.exit
      (bank baseStore (AX.newBundle axConstructors (AX.factors axConstructors a b c))
        ((AX.reorder (AX.heads axConstructors a b c x)).foldr cantor suffix) a b c) := by
  have initial : Seen SourceControl.sourceStep nodes begin Source.AXSites.entry
      (snapshot baseStore (cantorDecode suffix) ⟨a,b,c,[x,c]⟩) := by
    simpa only [snapshot,pack_cons,List.foldr_cons,List.foldr_nil,cantor_encode_decode] using here
  have done := initial.ax closed baseStore (cantorDecode suffix) a b c x []
  simpa only [snapshot,List.append_nil,pack_cons,cantor_encode_decode] using done

end I0_387Native.Program
