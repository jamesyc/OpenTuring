module

public import ZF171.Interpretation.NamedSemantics
public import ZF171.StatementORear
public import OpenTuring.Theory.ZF.ORear.ToZF.Result
public import OpenTuring.Calculus.ORear.Decode

/-! The cumulative-stage domain in an arbitrary model of O'Rear's five
structured set-theory axioms. The model can be externally ill-founded. -/

@[expose] public section
namespace ZF171.HullInterpretation.ORear
open OpenTuring.Calculus.ORear OpenTuring.ClassicalProof.Named OpenTuring.Theory.ZF.ORear

variable {V : Type u} (E : V → V → Prop)

def Sub (x y : V) : Prop := ∀ z, E z x → E z y
def RegularOn (h : V) : Prop := ∀ S, Sub E S h → (∃ z, E z S) →
    ∃ m, E m S ∧ ∀ z, E z S → ¬ E z m
def Hierarchy (h : V) : Prop := RegularOn E h ∧ ∀ S, E S h → ∀ x,
    E x S ↔ ∃ T, E T h ∧ E T S ∧ Sub E x T
def WF (x : V) : Prop := ∃ h, Hierarchy E h ∧ ∃ S, E S h ∧ E x S

private theorem sub_eval (s : Nat → V) {K a b} (ha : a ≠ K) (hb : b ≠ K) :
    Holds E s (fSub K a b) ↔ Sub E (s a) (s b) := by
  simp [fSub,Holds,Sub,Function.update_of_ne ha,Function.update_of_ne hb]

private theorem reg_eval (s : Nat → V) {K h : Nat} (hh : h < K) :
    Holds E s (fRegOn K h) ↔ RegularOn E (s h) := by
  simp (disch := omega) only [fRegOn, Holds, sub_eval,
    RegularOn, Function.update_self, Function.update_of_ne]
  simp [not_imp,not_forall]
private theorem hier_eval (s : Nat → V) {K h : Nat} (hh : h < K) :
    Holds E s (fIsHier K h) ↔ Hierarchy E (s h) := by
  simp (disch := omega) only [fIsHier, holds_and, reg_eval _ _ hh,
    sub_eval, Holds, Hierarchy, Function.update_self, Function.update_of_ne]
  simp [not_imp,not_forall,iff_iff_implies_and_implies]
private theorem wf_eval (s : Nat → V) {K x : Nat} (hx : x < K) :
    Holds E s (fWF K x) ↔ WF E (s x) := by
  simp (disch := omega) only [fWF, holds_ex, hier_eval, Holds, WF,
    Function.update_self,Function.update_of_ne]
  simp [not_imp,not_forall]

abbrev Part := {x : V // WF E x}

def Mem (x y : Part E) : Prop := E x.1 y.1

theorem rel_eval (s : Nat → Part E) (K : Nat) {p : FOFormula} (hp : p.freshVar ≤ K) :
    Holds E (fun i => (s i).1) (relK K p) ↔ Holds (Mem E) s p := by
  induction p generalizing s with
  | bot | mem => rfl
  | eq x y => exact Subtype.ext_iff.symm
  | imp p q ip iq =>
    exact imp_congr (ip _ (Nat.le_trans (Nat.le_max_left _ _) hp))
      (iq _ (Nat.le_trans (Nat.le_max_right _ _) hp))
  | all i p ih =>
    have hi : i < K := Nat.le_trans (Nat.le_max_left _ _) hp
    have hbody : p.freshVar ≤ K := Nat.le_trans (Nat.le_max_right _ _) hp
    change (∀ a, Holds E (Function.update (fun i => (s i).1) i a) (fWF K i) →
        Holds E (Function.update (fun i => (s i).1) i a) (relK K p)) ↔ _
    have update (a : Part E) : (fun j => ((Function.update s i a) j).1) =
        Function.update (fun j => (s j).1) i a.1 := by
      funext j; by_cases h : j=i <;> simp [h,Function.update_of_ne]
    simp only [wf_eval _ _ hi, Function.update_self]
    constructor
    · intro h a
      exact (ih _ hbody).mp ((update a).symm ▸ h a.1 a.2)
    · intro h a ha
      rw [← update (⟨a, ha⟩ : Part E)]
      exact (ih _ hbody).mpr (h ⟨a,ha⟩)

def Model : Prop := ∀ p, ZFAx p → ∀ s : Nat → V, Holds E s p

/-- Semantic round trip through O'Rear's Gödel numbering. The code used for
falsity is the negation of reflexivity at variable zero. -/
theorem source_code_eval (s : Nat → V) (p : FOFormula) :
    Holds E s (decodeZF (toZFCode p)) ↔ Holds E s p := by
  induction p generalizing s with
  | bot =>
    simp [toZFCode, zfBot, Holds, FOFormula.not]
  | eq | mem => simp [toZFCode]
  | imp p q ip iq =>
    simp only [toZFCode, decodeZF_zfImp, Holds]
    exact imp_congr (ip s) (iq s)
  | all i p ih =>
    simp only [toZFCode, decodeZF_zfAll, Holds]
    exact forall_congr' fun x => ih (Function.update s i x)

/-- A model validating the actual Hilbert proof predicate satisfies all five
structured axioms, including every replacement instance. -/
theorem model_of_hilbert
    (sound : ∀ c, ConjectureMachines.ZFProvable c → ∀ s : Nat → V, Holds E s (decodeZF c)) :
    Model E := fun p hp s => (source_code_eval E s p).mp (sound _ (ZF171.orear_provable_iff.mp (zfAx_sound p hp)) s)

private theorem valid {p : FOFormula} (M : Model E) (d : ND ZFAx [] p) (s : Nat → V) :
    Holds E s p := nd_sound E M d s (by simp)


private theorem interp_identity (p : FOFormula) : p.interp .eq .mem = p := by
  induction p <;> simp_all [FOFormula.interp]

/-- Every derivation in the coded Hilbert calculus is valid in each
membership structure satisfying its five structured axioms. -/
theorem hilbert_sound (M : Model E) {c : Nat} (hc : ConjectureMachines.ZFProvable c) (s : Nat → V) :
    Holds E s (decodeZF c) := by
  have d := zfProvable_interp_to_nd (Ax := ZFAx) .eq .mem
    (fun v x y hx hy => by simp [FOFormula.hasFree, natEq_false_of_ne hx, natEq_false_of_ne hy])
    (fun v x y hx hy => by simp [FOFormula.hasFree, natEq_false_of_ne hx, natEq_false_of_ne hy])
    ND.eqRefl ND.b7 ND.eqTrans ND.eqMemL ND.eqMemR
    (by simpa [interp_identity, axExt, foAxExt] using (ND.ax (Γ := []) ZFAx.ext))
    (fun c => by simpa [interp_identity, axRep, axRepRhs, foAxRep, foAxRepRhs]
                 using (ND.ax (Γ := []) (ZFAx.rep (decodeZF c))))
    (by simpa [interp_identity, axPow, foAxPow] using (ND.ax (Γ := []) ZFAx.pow))
    (by simpa [interp_identity, axUni, foAxUni] using (ND.ax (Γ := []) ZFAx.uni))
    (by simpa [interp_identity, axInf, axInfSingleton, foAxInf, foAxInfSingleton]
         using (ND.ax (Γ := []) ZFAx.inf)) (ZF171.orear_provable_iff.mpr hc)
  simp only [interp_identity] at d
  exact valid E M d s

theorem part_nonempty [Nonempty V] (M : Model E) : Nonempty (Part E) := by
  let s : Nat → V := fun _ => Classical.choice (inferInstance : Nonempty V)
  have h := valid E M ((stagesKit basicSetsKit).nonempty [] 1 0 (by decide)) s
  obtain ⟨x,hx⟩ := (holds_ex E _ _ _).mp h
  exact ⟨x,(wf_eval _ _ (by decide : 0 < 1)).mp hx⟩

private theorem wf_member (M : Model E) {x y} (h : WF E x) (hy : E y x) : WF E y := by
  let s : Nat → V := fun i => if i=0 then x else y
  have hh := valid E M ((stagesKit basicSetsKit).elem [] 2 0 1
    (by decide) (by decide) (by decide)) s
  change Holds E s (fWF 2 0) → E (s 1) (s 0) → Holds E s (fWF 2 1) at hh
  rw [wf_eval _ _ (by decide : 0 < 2),wf_eval _ _ (by decide : 1 < 2)] at hh
  exact hh h hy

theorem part_extensional (M : Model E) (x y : Part E)
    (agree : ∀ z : Part E, Mem E z x ↔ Mem E z y) : x = y := by
  apply Subtype.ext
  let s : Nat → V := fun i => if i=0 then x.1 else y.1
  have ext := M _ ZFAx.ext s
  change Holds E s (.all 2 ((FOFormula.imp (.mem 2 0) (.mem 2 1)).and (.imp (.mem 2 1) (.mem 2 0)))) → _ at ext
  exact ext (fun z => (holds_and E _ _ _).mpr ⟨fun hz => (agree ⟨z,wf_member E M x.2 hz⟩).mp hz,
    fun hz => (agree ⟨z,wf_member E M y.2 hz⟩).mpr hz⟩)

/-- The coded form of every structured CGB2 axiom holds on the
stage-defined domain of every model of the five O'Rear axioms. -/
theorem coded_axiom_holds (M : Model E) {p : FOFormula} (hp : CGB2Ax p) (s : Nat → Part E) :
    Holds (Mem E) s (cgbDec (toCGB2 p)) := by
  let c := toCGB2 p
  let K := c+1
  let kS := stagesKit basicSetsKit
  have cd := cgb2_compile kS (gAx_of_hull kS (hullWF basicSetsKit kS)) (cgb2Ax_sound _ hp)
    K (List.range K) (by dsimp [c,K]; omega)
    (fun _ hm => List.mem_range.mp hm)
    (fun i free => List.mem_range.mpr (Nat.lt_trans (cgbDec_hasFree_lt free) (Nat.lt_succ_self _)))
  have h := nd_sound E M cd (fun i => (s i).1) (by
    intro p pMem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pMem
    exact (wf_eval E _ (List.mem_range.mp hi)).mpr (s i).2)
  exact (rel_eval E s K (Nat.le_trans (cgbDec_freshVar _) (Nat.le_succ _))).mp h

end ZF171.HullInterpretation.ORear
