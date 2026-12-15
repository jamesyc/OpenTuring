module
public import OpenTuring.Theory.NF.ArithmeticFormula.Canonical
public import OpenTuring.Theory.NF.ArithmeticReading
public import OpenTuring.Logic.Membership.Foundation.Builders
public import OpenTuring.FirstOrder.DirectTranslation.Templates
public import Foundation.FirstOrder.Arithmetic.Basic

/-! Fixed, parameter-free arithmetic templates for pure NF. These templates
use the canonical finite-cardinal natural numbers. They do not mention
Cantorian sets or any machine. Function graphs place their output first,
as required by the generic direct-interpretation interface. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticInterpretation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership UncheckedSetFormula
open OpenTuring.SetTheory.FiniteCardinal
open ArithmeticFormula

def domainFormula : SetTheorySemisentence 1 :=
  Foundation.ofBuilder (withCanonical (fun _ domain => mem 0 domain))
    (scope_withCanonical _ (scope_mem (by omega) (by omega)))

def zeroFormula : SetTheorySemisentence 1 :=
  Foundation.ofBuilder (withCanonical (fun origin _ => eq 0 origin))
    (scope_withCanonical _ (scope_eq (by omega) (by omega)))

def oneFormula : SetTheorySemisentence 1 :=
  Foundation.ofBuilder (withCanonical (fun origin _ => classSuccessor origin 0))
    (scope_withCanonical _ (scope_classSuccessor (by omega) (by omega)))

def addFormula : SetTheorySemisentence 3 :=
  Foundation.ofBuilder (withCanonical (fun origin domain =>
    ArithmeticFormula.addition domain origin 1 2 0))
    (scope_withCanonical _ (ArithmeticFormula.scope_addition
      (by omega) (by omega) (by omega) (by omega) (by omega)))

def mulFormula : SetTheorySemisentence 3 :=
  Foundation.ofBuilder (withCanonical (fun origin domain =>
    ArithmeticFormula.multiplication domain origin 1 2 0))
    (scope_withCanonical _ (ArithmeticFormula.scope_multiplication
      (by omega) (by omega) (by omega) (by omega) (by omega)))

def ltBody (origin domain : Nat) : UncheckedSetFormula :=
  someIn domain fun d => someSet fun next =>
    both (classSuccessor d next) (ArithmeticFormula.addition domain origin 0 next 1)

theorem scope_ltBody {n origin domain : Nat} (size : 2 ≤ n)
    (hz : origin < n) (hd : domain < n) : Scoped n (ltBody origin domain) := by
  simp (disch := omega) only [ltBody,scope_someIn,scope_someSet,scope_both,
    scope_classSuccessor,ArithmeticFormula.scope_addition,and_self]

def ltFormula : SetTheorySemisentence 2 :=
  Foundation.ofBuilder (withCanonical ltBody)
    (scope_withCanonical _ (scope_ltBody (by omega) (by omega) (by omega)))

def templates : OpenTuring.FirstOrder.DirectTemplates ℒₛₑₜ ℒₒᵣ where
  domain := ⟨domainFormula⟩
  rel r := match r with
    | .eq => ⟨“x y. x = y”⟩
    | .lt => ⟨ltFormula⟩
  func f := match f with
    | .zero => ⟨zeroFormula⟩
    | .one => ⟨oneFormula⟩
    | .add => ⟨addFormula⟩
    | .mul => ⟨mulFormula⟩

variable {V : Type u} [SetStructure V] [Nonempty V]
    (model : SetModel (fun x y : V => x ∈ y))

theorem domain_eval (x : V) : V ⊧/![x] domainFormula ↔ x ∈ model.canonicalNaturals.domain := by
  simp (disch := omega) [domainFormula,Foundation.ofBuilder_eval _ _ _ x,
    holds_withCanonical model,holds_mem,presentationEnv,ScopedFormula.extendEnv,
    Store.get_set,Store.get_set_other,SetModel.canonicalNaturals]

theorem zero_eval (x : V) : V ⊧/![x] zeroFormula ↔ x = model.canonicalNaturals.zero := by
  simp (disch := omega) [zeroFormula,Foundation.ofBuilder_eval _ _ _ x,
    holds_withCanonical model,holds_eq,presentationEnv,ScopedFormula.extendEnv,
    Store.get_set,Store.get_set_other,SetModel.canonicalNaturals]

theorem one_eval (x : V) :
    V ⊧/![x] oneFormula ↔ model.canonicalNaturals.succ model.canonicalNaturals.zero = x := by
  simp (disch := omega) [oneFormula,Foundation.ofBuilder_eval _ _ _ x,
    holds_withCanonical model,holds_classSuccessor,successor_iff model,
    presentationEnv,ScopedFormula.extendEnv,Store.get_set,Store.get_set_other,
    SetModel.canonicalNaturals]

theorem add_eval (x y out : V) : V ⊧/![out,x,y] addFormula ↔
    model.canonicalNaturals.add model x y = out := by
  simp (disch := first | omega | (simp [presentationEnv,Store.get_set,Store.get_set_other]))
    [addFormula,Foundation.ofBuilder_eval _ _ _ out,holds_withCanonical model,
      holds_addition model model.finitePresentation,presentationEnv,ScopedFormula.extendEnv,
      Store.get_set,Store.get_set_other,SetModel.canonicalNaturals]

theorem mul_eval (x y out : V) : V ⊧/![out,x,y] mulFormula ↔
    model.canonicalNaturals.mul model x y = out := by
  simp (disch := first | omega | (simp [presentationEnv,Store.get_set,Store.get_set_other]))
    [mulFormula,Foundation.ofBuilder_eval _ _ _ out,holds_withCanonical model,
      holds_multiplication model model.finitePresentation,presentationEnv,ScopedFormula.extendEnv,
      Store.get_set,Store.get_set_other,SetModel.canonicalNaturals]

theorem lt_eval (x y : V) : V ⊧/![x,y] ltFormula ↔
    ∃ d, d ∈ model.canonicalNaturals.domain ∧
      model.canonicalNaturals.add model x (model.canonicalNaturals.succ d) = y := by
  simp (disch := first | omega | (simp (disch := omega) [presentationEnv,Store.get_set,Store.get_set_other]))
    [ltFormula,Foundation.ofBuilder_eval _ _ _ x,holds_withCanonical model,ltBody,
      holds_someIn,holds_someSet,holds_both,holds_classSuccessor,successor_iff model,
      holds_addition model model.finitePresentation,presentationEnv,ScopedFormula.extendEnv,
      Store.get_set,Store.get_set_other,SetModel.canonicalNaturals]

end OpenTuring.Theory.NF.ArithmeticInterpretation
