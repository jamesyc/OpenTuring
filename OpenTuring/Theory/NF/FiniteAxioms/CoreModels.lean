module
public import OpenTuring.Theory.NF.FiniteAxioms.Theory
public import OpenTuring.Theory.NF.FiniteAxioms.CoreSatisfaction

/-! Native first-order model adapters for the pure NF finite core. Native
equality may identify different carrier elements. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder

def signatureOf {A : Type u} (ambient : Tarski.Structure language A) : Signature A where
  zero := ambient.func FunctionSymbol.zero ![]
  function index x y := ambient.func (FunctionSymbol.binary index) ![x,y]
  equal x y := ambient.rel RelationSymbol.equal ![x,y]
  member x y := ambient.rel RelationSymbol.member ![x,y]

theorem structureOf_signatureOf {A : Type u} (ambient : Tarski.Structure language A) :
    structureOf (signatureOf ambient) = ambient := by
  apply Tarski.Structure.ext
  · funext k symbol values
    cases symbol with
    | zero =>
      change ambient.func FunctionSymbol.zero ![] = ambient.func FunctionSymbol.zero values
      congr 1
      exact funext (fun i => Fin.elim0 i)
    | binary index =>
      change ambient.func (FunctionSymbol.binary index) ![values 0,values 1] =
        ambient.func (FunctionSymbol.binary index) values
      congr 1
      funext i
      exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.elim0 i) i) i
  · funext k symbol values
    have vector (values : Fin 2 → A) : ![values 0,values 1] = values := by
      funext i
      exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.elim0 i) i) i
    cases symbol <;> change ambient.rel _ ![values 0,values 1] = ambient.rel _ values
    all_goals rw [vector]

theorem coreSatisfies_iff_models {A : Type u} [Nonempty A] (s : Signature A) :
    letI := structureOf s
    CoreSatisfies s ↔ A↓[language] ⊧* coreTheory := by
  let := structureOf s
  rw [models_theory_iff]
  constructor
  · intro h p hp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    exact h c
  · intro h c
    exact h _ (List.mem_map.mpr ⟨c,coreClauses_complete c,rfl⟩)

end OpenTuring.Theory.NF.FiniteAxioms
