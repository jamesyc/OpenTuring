module
public import I0_387.Source.NamedClosure
public import I0_387.Source.NativeTheory
public import I0_387.Source.NamedSemantics

@[expose] public section

/-! Every native source axiom is derivable in its effective search
presentation. The equality argument also covers nonnormal Tarski models. -/
namespace I0_387Native.SearchAxioms
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Arithmetic
open NamedTransport
open NamedTransport.NamedFormula (closedSentence_models)
open OpenTuring.Calculus.SevenHead.Generic
open I0_387.Source
open OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.Calculus.TaggedExpressions.Transpose
variable {C : CalculusConfig}
local notation "N" => namedLogic C
local notation "K" => OpenTuring.Calculus.SevenHead.Generic.EqLogic.toLogic (namedLogic C)

private def atomName (r : Language.Set.Rel 2) (a b : Nat) : NamedFormula :=
  match r with | .eq => .equal a b | .mem => .mem a b

private theorem atom_left (r : Language.Set.Rel 2) (a b x : Nat) :
    (K).Prov ((K).imp ((N).E a b) ((K).imp (atomName r a x).code (atomName r b x).code)) := by
  cases r with
  | mem => exact namedLogic_mem_left C a b x
  | eq =>
    have same : (K).Ctx [(N).E a b] ((N).E a b) := .head
    exact (.mp same (.thm ((N).eLeftIff trivial trivial trivial)) :
      (K).Ctx [(N).E a b] ((K).iff ((N).E a x) ((N).E b x))).andLeft.deduction.empty

private theorem atom_right (r : Language.Set.Rel 2) (a b x : Nat) :
    (K).Prov ((K).imp ((N).E a b) ((K).imp (atomName r x a).code (atomName r x b).code)) := by
  cases r with
  | mem => exact namedLogic_mem_right C a b x
  | eq =>
    have same : (K).Ctx [(N).E a b] ((N).E a b) := .head
    exact (.mp same (.thm ((N).eRightIff trivial trivial trivial)) :
      (K).Ctx [(N).E a b] ((K).iff ((N).E x a) ((N).E x b))).andLeft.deduction.empty

private def respectEq (r : Language.Set.Rel 2) : NamedFormula :=
  .imp (.equal 0 2) (.imp (.equal 1 3) (.imp (atomName r 0 1) (atomName r 2 3)))

private theorem respectEq_proof (r : Language.Set.Rel 2) : (K).Prov (respectEq r).code := by
  have ctx : (K).Ctx [(atomName r 0 1).code,(N).E 1 3,(N).E 0 2] (atomName r 2 3).code := by
    have left : (K).Ctx [(atomName r 0 1).code,(N).E 1 3,(N).E 0 2] (atomName r 2 1).code :=
      .mp .head (.mp (.hyp (by simp)) (.thm (atom_left r 0 2 1)))
    exact .mp left (.mp (.hyp (by simp)) (.thm (atom_right r 1 3 2)))
  exact ctx.deduction.deduction.deduction.empty

section Models
variable (M : Type) [Nonempty M] [Tarski.Structure ℒₛₑₜ M] [M↓[ℒₛₑₜ] ⊧* C.searchedTheory]
include C

theorem holds_of_named_proof (p : NamedFormula) (proof : (K).Prov p.code) :
    ∀ s : Nat → M, p.eval s :=
  (closedSentence_models p).mp (consequence_iff'.mp
    (Theory.Proof.sound (NamedTransport.proves_named_closure p proof)) M)

private def pairVal (r : Language.Set.Rel 2) (x y : M) : Prop :=
  Tarski.Structure.rel (L := ℒₛₑₜ) r ![x,y]

omit C in
private theorem pairEq (x y : M) :
    (Semiformula.Operator.Eq.eq (L := ℒₛₑₜ)).val ![x,y] ↔ pairVal M .eq x y := by
  simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq,
    Semiformula.eval_rel',pairVal,Semiterm.val_bvar]
  rfl

private theorem eval_respects (r : Language.Set.Rel 2) (a b c d : M) :
    pairVal M .eq a c → pairVal M .eq b d → pairVal M r a b → pairVal M r c d := by
  let s (n : Nat) := (![a,b,c,d] : Fin 4 → M) ⟨n % 4,Nat.mod_lt _ (by decide)⟩
  have seen := holds_of_named_proof (C := C) M (respectEq r) (respectEq_proof r) s
  cases r <;> simpa [respectEq,atomName,NamedFormula.eval,s,pairVal] using seen

private theorem models_relExt (r : Language.Set.Rel 2) : M↓[ℒₛₑₜ] ⊧ Theory.Eq.relExt r := by
  have reading : M↓[ℒₛₑₜ] ⊧ Theory.Eq.relExt r ↔
      ∀ e : Fin 4 → M, (pairVal M .eq (e 0) (e 2) ∧ pairVal M .eq (e 1) (e 3)) →
        pairVal M r (e 0) (e 1) → pairVal M r (e 2) (e 3) := by
    simp [Theory.Eq.relExt,models_iff,Semiformula.Realize,pairVal,
      Matrix.fun_eq_vec_two,Matrix.vec_single_eq_const]
    rfl
  exact reading.mpr fun e both => eval_respects (C := C) M r _ _ _ _ both.1 both.2

theorem models_equality : M↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ := by
  constructor
  intro σ clause
  cases clause with
  | refl =>
    have h (a : M) : pairVal M .eq a a := by
      simpa only [NamedFormula.eval,pairVal] using
        holds_of_named_proof (C := C) M (.equal 0 0) (namedLogic_refl C 0) (fun _ => a)
    simpa [Theory.Eq.refl,models_iff,pairEq M] using h
  | symm =>
    have h (a b : M) : pairVal M .eq a b → pairVal M .eq b a := by
      simpa [NamedFormula.eval,pairVal] using holds_of_named_proof (C := C) M
        (.imp (.equal 0 1) (.equal 1 0)) ((N).eSymm 0 1 trivial trivial) (fun i => if i=0 then a else b)
    simpa [Theory.Eq.symm,models_iff,pairEq M] using h
  | trans =>
    have h (a b c : M) : pairVal M .eq a b → pairVal M .eq b c → pairVal M .eq a c := by
      simpa [NamedFormula.eval,pairVal] using holds_of_named_proof (C := C) M
        (.imp (.equal 0 1) (.imp (.equal 1 2) (.equal 0 2))) ((N).eTrans 0 1 2 trivial trivial trivial)
        (fun i => if i=0 then a else if i=1 then b else c)
    simpa [Theory.Eq.trans,models_iff,pairEq M] using h
  | funcExt f => exact nomatch f
  | relExt r => cases r <;> exact models_relExt (C := C) M _
end Models

instance (C : CalculusConfig) : 𝗘𝗤 ℒₛₑₜ ⪯ C.searchedTheory :=
  WeakerThan.ofAxm! fun h => Theory.Proof.complete (consequence_iff'.mpr fun M _ _ _ =>
    (models_equality (C := C) M).models _ h)

theorem searched_irreflexivity : C.searchedTheory ⊢ NativeTheory.irreflexivity := by
  let p : NamedFormula := .all 0 (.imp (.mem 0 0) .falsity)
  have atom : (NamedFormula.mem 0 0).code = 1 := by
    simp [NamedFormula.code, OpenTuring.Internal.mem, OpenTuring.Internal.cantor_nat,
      OpenTuring.Encoding.Pairing.Cantor.pair]
  have identity : (K).Prov (NamedFormula.imp (.mem 0 0) .falsity).code := by
    change (K).Prov ((K).imp (NamedFormula.mem 0 0).code 1)
    rw [atom]
    exact (K).identity 1
  have proof : (K).Prov p.code := (K).gen 0 identity
  apply SetTheory.complete.{0}
  intro M _ _ _
  have h := @holds_of_named_proof C M inferInstance (SetTheory.standardStructure M) inferInstance
    p proof (fun _ => Classical.arbitrary M)
  have noLoop : ∀ x : M, x∉x := by
    dsimp [p,NamedFormula.eval,put] at h
    exact h
  simpa [NativeTheory.irreflexivity,models_iff] using noLoop

theorem named_code (f : Named) : recode (NamedFormula.fromNative f).code = NativeSemantics.code f := by
  induction f with
  | truth => exact recode_zero
  | mem a b =>
    cases a <;> cases b <;> simp [NamedFormula.fromNative, NamedFormula.code, recode_false,
      NativeSemantics.modelTag_nat, NativeSemantics.code, NativeSemantics.mem] <;> rfl
  | eq => simp [NamedFormula.fromNative, NamedFormula.code, NativeSemantics.modelTag_nat,
      NativeSemantics.code, NativeSemantics.equal]
  | all a p ih => simp [NamedFormula.fromNative, NamedFormula.code, NativeSemantics.modelTag_nat,
      NativeSemantics.code, NativeSemantics.all, ih]
  | imp a b ha hb => simp [NamedFormula.fromNative, NamedFormula.code, NativeSemantics.modelTag_nat,
      NativeSemantics.code, NativeSemantics.imp, ha, hb]

theorem native_closure {n : Nat} (proof : C.Prov n) : C.searchedTheory ⊢ SetSyntax.closedFormula n := by
  let p := NamedFormula.fromNative (NativeSemantics.decode n)
  have namedProof : (K).Prov p.code := (namedLogic_prov C _).mpr (by
    simpa only [p, named_code, NativeSemantics.code_decode] using proof)
  apply SetTheory.complete.{0}
  intro M _ _ _
  have irrefl : ∀ x : M, x ∉ x := by
    simpa [NativeTheory.irreflexivity, models_iff] using
      (consequence_iff'.mp (Theory.Proof.sound (searched_irreflexivity (C := C))) M)
  exact (SetSyntax.models_closedFormula n).mpr fun v =>
    (NamedFormula.fromNative_eval (NativeSemantics.decode n) v irrefl).mp
      (holds_of_named_proof (C := C) M p namedProof v)

theorem native_weaker_than_searched (C : CalculusConfig) : NativeTheory.theory C ⪯ C.searchedTheory := by
  apply WeakerThan.ofAxm!
  intro σ member
  rcases member with eq | ax
  · exact WeakerThan.pbl (by_axm eq)
  · cases ax with
    | irrefl => exact searched_irreflexivity
    | choice => exact native_closure ((NativeSoundness.native_derivation_iff C _).mpr .choiceAx)
    | rank => exact native_closure ((NativeSoundness.native_derivation_iff C _).mpr .rankAx)
    | head a b c x f member =>
      apply native_closure
      exact (C.rules (V := Nat)).head
        (by simpa only [NativeSoundness.arithmeticConstructors_nat] using member)
    | bundle a b c left right =>
      have proof := (C.rules (V := Nat)).bundle left right
      apply native_closure
      change C.Prov (AX.oldBundle ArithmeticCalculus.constructors
        (AX.factors ArithmeticCalculus.constructors a b c)) at proof
      rw [NativeSoundness.arithmeticConstructors_nat] at proof
      exact proof

end I0_387Native.SearchAxioms
