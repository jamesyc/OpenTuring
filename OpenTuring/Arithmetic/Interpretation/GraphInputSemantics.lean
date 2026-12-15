module
public import OpenTuring.Arithmetic.Interpretation.DomainReading

/-! Term graph semantics with only the occurring input variables guarded.
An independent marker parameter may lie outside the arithmetic domain.
Unused bound or free variables impose no domain requirement. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.GraphInputSemantics
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
variable {Target : Language} {ι : Interp Target}
variable {W A : Type*} [Tarski.Structure Target W] [ORingStructure A]
variable {marker : W} {project : DomainAt ι marker → A}

def Inputs {ξ : Type*} {n : Nat} (bound : Fin n → W) (free : ξ → W)
    (numbers : Fin n → A) (parameters : ξ → A) : ArithmeticSemiterm ξ n → Prop
  | .bvar i => Represents project (bound i) (numbers i)
  | .fvar i => Represents project (free i) (parameters i)
  | .func _ terms => ∀ i, Inputs bound free numbers parameters (terms i)

theorem eval_template {ξ : Type*} {k n : Nat} (formula : Semisentence Target k)
    (arguments : Fin k → Semiterm Target ξ n) (bound : Fin n → W) (free : ξ → W) :
    (tplFor formula arguments).Eval bound free ↔
      formula.Evalb (fun i => (arguments i).val bound free) := by
  simp [tplFor,Semiformula.eval_substs,Semiformula.eval_emb]
  rfl

theorem eval_push {ξ : Type*} {n d : Nat} (bound : Fin (n+d) → W) (free : ξ → W)
    (index : Fin (n+d)) :
    (Semiterm.val bound free ∘ pushVFor (Target := Target) d index) =
      bound index :> (fun i : Fin n => bound (i.addNat d)) := by
  funext i
  cases i using Fin.cases <;> simp [pushVFor]

theorem cons_add {n d : Nat} (value : W) (bound : Fin (n+d) → W) (index : Fin n) :
    (value :> bound) (index.addNat (d+1)) = bound (index.addNat d) := by
  have same : index.addNat (d+1) = (index.addNat d).succ := Fin.ext (by simp [Nat.add_assoc])
  rw [same]
  simp

theorem eval_graph (reading : DomainReads ι marker project) {ξ : Type*} {n : Nat}
    (parameter : Semiterm Target ξ n) (term : ArithmeticSemiterm ξ n)
    (bound : Fin n → W) (free : ξ → W) (numbers : Fin n → A) (parameters : ξ → A)
    (represented : Inputs (project := project) bound free numbers parameters term)
    (parameter_value : parameter.val bound free = marker) (output : W) :
    (GxFor ι parameter term).Eval (output :> bound) free ↔
      Represents project output (term.val numbers parameters) := by
  revert represented
  induction term generalizing output with
  | bvar index =>
    intro represented
    obtain ⟨point,same,value⟩ := represented
    have assignment : (fun i =>
        (![Rew.bShift parameter,#0,#index.succ] i : Semiterm Target ξ (n+1)).val
          (output :> bound) free) = ![marker,output,bound index] := by
      funext i
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0)) i <;>
        simp [parameter_value]
    simp only [GxFor,eval_template,assignment,← same,reading.eq]
    simp only [Semiterm.val_bvar,value]
  | fvar index =>
    intro represented
    obtain ⟨point,same,value⟩ := represented
    have assignment : (fun i =>
        (![Rew.bShift parameter,#0,&index] i : Semiterm Target ξ (n+1)).val
          (output :> bound) free) = ![marker,output,free index] := by
      funext i
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0)) i <;>
        simp [parameter_value]
    simp only [GxFor,eval_template,assignment,← same,reading.eq]
    simp only [Semiterm.val_fvar,value]
  | func symbol terms ih =>
    intro represented
    cases symbol with
    | zero =>
      have assignment : (fun i =>
          (![Rew.bShift parameter,#0] i : Semiterm Target ξ (n+1)).val
            (output :> bound) free) = ![marker,output] := by
        funext i
        refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) i <;> simp [parameter_value]
      simp only [GxFor,eval_template,assignment,reading.zero]
      rfl
    | one =>
      have assignment : (fun i =>
          (![Rew.bShift parameter,#0] i : Semiterm Target ξ (n+1)).val
            (output :> bound) free) = ![marker,output] := by
        funext i
        refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) i <;> simp [parameter_value]
      simp only [GxFor,eval_template,assignment,reading.one]
      rfl
    | add =>
      have assignment (a b : W) : (fun i =>
          (![Rew.bShift (Rew.bShift (Rew.bShift parameter)),#1,#0,#2] i :
            Semiterm Target ξ (n+3)).val (b :> a :> output :> bound) free) =
          ![marker,a,b,output] := by
        funext i
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))) i <;>
          simp [parameter_value]
      simp only [GxFor,Semiformula.eval_ex,LogicalConnective.HomClass.map_and,eval_template,
        Semiformula.eval_substs,eval_push (d := 3),cons_add (d := 2),cons_add (d := 1),
        cons_add (d := 0),Fin.addNat_zero,assignment,
        ih 0 _ (represented 0),ih 1 _ (represented 1),LogicalConnective.Prop.and_eq,
        Matrix.cons_val_one,Matrix.cons_val_zero]
      change (∃ a b : W,
        (Represents project a ((terms 0).val numbers parameters) ∧
          Represents project b ((terms 1).val numbers parameters)) ∧
          ι.add.Evalb ![marker,a,b,output]) ↔
        Represents project output ((terms 0).val numbers parameters + (terms 1).val numbers parameters)
      constructor
      · rintro ⟨_,_,⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩,operation⟩
        simpa only [ha,hb] using (reading.add a b output).mp operation
      · intro result
        obtain ⟨a,ha⟩ := reading.surj ((terms 0).val numbers parameters)
        obtain ⟨b,hb⟩ := reading.surj ((terms 1).val numbers parameters)
        exact ⟨a.val,b.val,⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩,
          (reading.add a b output).mpr (by rw [ha,hb]; exact result)⟩
    | mul =>
      have assignment (a b : W) : (fun i =>
          (![Rew.bShift (Rew.bShift (Rew.bShift parameter)),#1,#0,#2] i :
            Semiterm Target ξ (n+3)).val (b :> a :> output :> bound) free) =
          ![marker,a,b,output] := by
        funext i
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))) i <;>
          simp [parameter_value]
      simp only [GxFor,Semiformula.eval_ex,LogicalConnective.HomClass.map_and,eval_template,
        Semiformula.eval_substs,eval_push (d := 3),cons_add (d := 2),cons_add (d := 1),
        cons_add (d := 0),Fin.addNat_zero,assignment,
        ih 0 _ (represented 0),ih 1 _ (represented 1),LogicalConnective.Prop.and_eq,
        Matrix.cons_val_one,Matrix.cons_val_zero]
      change (∃ a b : W,
        (Represents project a ((terms 0).val numbers parameters) ∧
          Represents project b ((terms 1).val numbers parameters)) ∧
          ι.mul.Evalb ![marker,a,b,output]) ↔
        Represents project output ((terms 0).val numbers parameters * (terms 1).val numbers parameters)
      constructor
      · rintro ⟨_,_,⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩,operation⟩
        simpa only [ha,hb] using (reading.mul a b output).mp operation
      · intro result
        obtain ⟨a,ha⟩ := reading.surj ((terms 0).val numbers parameters)
        obtain ⟨b,hb⟩ := reading.surj ((terms 1).val numbers parameters)
        exact ⟨a.val,b.val,⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩,
          (reading.mul a b output).mpr (by rw [ha,hb]; exact result)⟩

end OpenTuring.Arithmetic.Interpretation.GraphInputSemantics
