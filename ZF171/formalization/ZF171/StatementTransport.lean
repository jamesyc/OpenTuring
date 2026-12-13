module

public import ZF171.Logic.History
public import ZF171.StatementHistory

/-! Checked translations between the frozen Comparator syntax and the shared ZF theory. -/

@[expose] public section

namespace ZF171.StatementTransport

namespace ToShared
open ZF171.Statement.Theory

def formula : Formula → OpenTuring.Logic.Membership.Formula
  | .bot => .bot
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .and p q => .and (formula p) (formula q)
  | .or p q => .or (formula p) (formula q)
  | .imp p q => .imp (formula p) (formula q)
  | .all p => .all (formula p)
  | .ex p => .ex (formula p)

@[simp] theorem rename (p : Formula) (σ : Nat → Nat) :
    formula (ZF171.Statement.Theory.rename σ p) = OpenTuring.Logic.Membership.rename σ (formula p) := by
  induction p generalizing σ <;> simp [ZF171.Statement.Theory.rename, OpenTuring.Logic.Membership.rename, formula, *] <;> rfl

@[simp] theorem bound (p : Formula) (n : Nat) :
    OpenTuring.Logic.Membership.Bound (formula p) n ↔ Bound p n := by
  induction p generalizing n <;> simp [formula, Bound, OpenTuring.Logic.Membership.Bound, *]

@[simp] theorem allPrefix (n : Nat) (p : Formula) :
    formula (ZF171.Statement.Theory.allPrefix n p) = OpenTuring.Logic.Membership.allPrefix n (formula p) := by
  induction n <;> simp [ZF171.Statement.Theory.allPrefix, OpenTuring.Logic.Membership.allPrefix, formula, *]

theorem mapAxiom {p : Formula} (h : Axiom p) : OpenTuring.Theory.ZF.Axiom (formula p) := by
  rcases h with fixed | ⟨n, b, hb, rfl⟩ | ⟨n, b, hb, rfl⟩
  · apply Or.inl
    rcases fixed with h | h | h | h | h | h | h | h | h | h | h <;>
      subst p <;> repeat' first | exact Or.inl rfl | exact rfl | apply Or.inr
  · exact Or.inr (Or.inl ⟨n, formula b, (bound b _).mpr hb, by
      simp [separationSchema, OpenTuring.SetTheory.Axioms.separationSchema, separationFormula,
        OpenTuring.SetTheory.Axioms.separationFormula, sourceIff, OpenTuring.Logic.Membership.sourceIff, formula]
      rfl⟩)
  · exact Or.inr (Or.inr ⟨n, formula b, (bound b _).mpr hb, by
      simp [replacementSchema, OpenTuring.SetTheory.Axioms.replacementSchema, replacementFormula,
        OpenTuring.SetTheory.Axioms.replacementFormula, functionalityFormula,
        OpenTuring.SetTheory.Axioms.functionalityFormula, sourceIff, OpenTuring.Logic.Membership.sourceIff,
        formula]
      rfl⟩)

def row : ZF171.Statement.Theory.Row → OpenTuring.Logic.Membership.Row
  | .seq Γ a => .seq (Γ.map formula) (formula a)
  | .branches Γ a b c => .branches (Γ.map formula) (formula a) (formula b) (formula c)

@[simp] theorem shiftContext (Γ : Context) :
    (ZF171.Statement.Theory.shiftContext Γ).map formula = OpenTuring.Logic.Membership.shiftContext (Γ.map formula) := by
  simp [ZF171.Statement.Theory.shiftContext, OpenTuring.Logic.Membership.shiftContext, List.map_map,
    ZF171.Statement.Theory.shift, OpenTuring.Logic.Membership.shift, Function.comp_def]

private theorem substMap_eq (t : Nat) :
    ZF171.Statement.Theory.substMap t = OpenTuring.Logic.Membership.substMap t := rfl

theorem nd {r : ZF171.Statement.Theory.Row} (h : ND r) : OpenTuring.Logic.Membership.ND (row r) := by
  induction h with
  | ctx hm => exact .ctx (List.mem_map_of_mem hm)
  | pc => exact .pc _ _ _
  | ii _ h => exact .ii h
  | ie _ _ h k => exact .ie h k
  | exp _ h => exact .exp h
  | ci _ _ h k => exact .ci h k
  | ce1 _ h => exact .ce1 h
  | ce2 _ h => exact .ce2 h
  | di1 _ h => exact .di1 h
  | di2 _ h => exact .di2 h
  | branchPair _ _ h k => exact .branchPair h k
  | de _ _ h k => exact .de h k
  | wk sub _ h =>
    apply OpenTuring.Logic.Membership.ND.wk _ h
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map_of_mem (sub a ha)
  | allI _ h =>
    exact .allI (by simpa only [row, shiftContext] using h)
  | allE t _ h =>
    simpa only [row, ZF171.Statement.Theory.subst, OpenTuring.Logic.Membership.subst, rename, substMap_eq] using
      OpenTuring.Logic.Membership.ND.allE t h
  | exI t _ h =>
    exact .exI t (by simpa only [row, ZF171.Statement.Theory.subst, OpenTuring.Logic.Membership.subst, rename, substMap_eq] using h)
  | exE _ _ h k =>
    exact .exE h (by
      simpa only [row, List.map_cons, shiftContext, ZF171.Statement.Theory.shift,
        OpenTuring.Logic.Membership.shift, rename] using k)

theorem provable {p : Formula} (h : Provable p) : OpenTuring.Theory.ZF.Provable (formula p) := by
  obtain ⟨Γ, hΓ, h⟩ := h
  refine ⟨Γ.map formula, ?_, nd h⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact mapAxiom (hΓ p hp)
end ToShared

namespace ToPublished
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Axioms
open OpenTuring.Theory.ZF

def formula : Formula → ZF171.Statement.Theory.Formula
  | .bot => .bot
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .and p q => .and (formula p) (formula q)
  | .or p q => .or (formula p) (formula q)
  | .imp p q => .imp (formula p) (formula q)
  | .all p => .all (formula p)
  | .ex p => .ex (formula p)

@[simp] theorem roundtrip (p : Formula) : ToShared.formula (formula p) = p := by
  induction p <;> simp [formula, ToShared.formula, *]

@[simp] theorem rename (p : Formula) (σ : Nat → Nat) :
    formula (OpenTuring.Logic.Membership.rename σ p) = ZF171.Statement.Theory.rename σ (formula p) := by
  induction p generalizing σ <;> simp [OpenTuring.Logic.Membership.rename, ZF171.Statement.Theory.rename, formula, *] <;> rfl

@[simp] theorem bound (p : Formula) (n : Nat) :
    ZF171.Statement.Theory.Bound (formula p) n ↔ Bound p n := by
  simpa only [roundtrip] using (ToShared.bound (formula p) n).symm

@[simp] theorem eval (p : Formula) {V : Type u} (E : V → V → Prop) (s : Nat → V) :
    ZF171.Statement.Theory.eval E (formula p) s ↔ OpenTuring.Logic.Membership.eval E p s := by
  induction p generalizing s <;> simp [formula, ZF171.Statement.Theory.eval, OpenTuring.Logic.Membership.eval, *] <;> rfl

@[simp] theorem allPrefix (n : Nat) (p : Formula) :
    formula (OpenTuring.Logic.Membership.allPrefix n p) = ZF171.Statement.Theory.allPrefix n (formula p) := by
  induction n <;> simp [OpenTuring.Logic.Membership.allPrefix, ZF171.Statement.Theory.allPrefix, formula, *]

theorem mapAxiom {p : Formula} (h : Axiom p) : ZF171.Statement.Theory.Axiom (formula p) := by
  rcases h with fixed | ⟨n, b, hb, rfl⟩ | ⟨n, b, hb, rfl⟩
  · apply Or.inl
    rcases fixed with h | h | h | h | h | h | h | h | h | h | h <;>
      subst p <;> repeat' first | exact Or.inl rfl | exact rfl | apply Or.inr
  · exact Or.inr (Or.inl ⟨n, formula b, (bound b _).mpr hb, by
      simp [separationSchema, ZF171.Statement.Theory.separationSchema, separationFormula,
        ZF171.Statement.Theory.separationFormula, sourceIff, ZF171.Statement.Theory.sourceIff, formula]
      rfl⟩)
  · exact Or.inr (Or.inr ⟨n, formula b, (bound b _).mpr hb, by
      simp [replacementSchema, ZF171.Statement.Theory.replacementSchema, replacementFormula,
        ZF171.Statement.Theory.replacementFormula, functionalityFormula, ZF171.Statement.Theory.functionalityFormula,
        sourceIff, ZF171.Statement.Theory.sourceIff, formula]
      rfl⟩)

def row : OpenTuring.Logic.Membership.Row → ZF171.Statement.Theory.Row
  | .seq Γ a => .seq (Γ.map formula) (formula a)
  | .branches Γ a b c => .branches (Γ.map formula) (formula a) (formula b) (formula c)

@[simp] theorem shiftContext (Γ : Context) :
    (OpenTuring.Logic.Membership.shiftContext Γ).map formula = ZF171.Statement.Theory.shiftContext (Γ.map formula) := by
  simp [OpenTuring.Logic.Membership.shiftContext, ZF171.Statement.Theory.shiftContext, List.map_map,
    OpenTuring.Logic.Membership.shift, ZF171.Statement.Theory.shift, Function.comp_def]

private theorem substMap_eq (t : Nat) :
    OpenTuring.Logic.Membership.substMap t = ZF171.Statement.Theory.substMap t := rfl

theorem nd {r : OpenTuring.Logic.Membership.Row} (h : ND r) : ZF171.Statement.Theory.ND (row r) := by
  induction h with
  | ctx hm => exact .ctx (List.mem_map_of_mem hm)
  | pc => exact .pc _ _ _
  | ii _ h => exact .ii h
  | ie _ _ h k => exact .ie h k
  | exp _ h => exact .exp h
  | ci _ _ h k => exact .ci h k
  | ce1 _ h => exact .ce1 h
  | ce2 _ h => exact .ce2 h
  | di1 _ h => exact .di1 h
  | di2 _ h => exact .di2 h
  | branchPair _ _ h k => exact .branchPair h k
  | de _ _ h k => exact .de h k
  | wk sub _ h =>
    apply ZF171.Statement.Theory.ND.wk _ h
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map_of_mem (sub a ha)
  | allI _ h =>
    exact .allI (by simpa only [row, shiftContext] using h)
  | allE t _ h =>
    simpa only [row, OpenTuring.Logic.Membership.subst, ZF171.Statement.Theory.subst, rename, substMap_eq] using
      ZF171.Statement.Theory.ND.allE t h
  | exI t _ h =>
    exact .exI t (by simpa only [row, OpenTuring.Logic.Membership.subst, ZF171.Statement.Theory.subst, rename, substMap_eq] using h)
  | exE _ _ h k =>
    exact .exE h (by
      simpa only [row, List.map_cons, shiftContext, OpenTuring.Logic.Membership.shift,
        ZF171.Statement.Theory.shift, rename] using k)

theorem provable {p : Formula} (h : Provable p) : ZF171.Statement.Theory.Provable (formula p) := by
  obtain ⟨Γ, hΓ, h⟩ := h
  refine ⟨Γ.map formula, ?_, nd h⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact mapAxiom (hΓ p hp)

theorem model {V : Type u} {E : V → V → Prop} (h : ZF171.Statement.Theory.Model E) : Model E :=
  fun p hp s => (eval p E s).mp (h (formula p) (mapAxiom hp) s)
end ToPublished

theorem consistent (h : ZF171.Statement.Theory.Consistent) : OpenTuring.Theory.ZF.Consistent :=
  fun hp => h (ToPublished.provable hp)

theorem provable_iff (p : OpenTuring.Logic.Membership.Formula) :
    ZF171.Statement.Theory.Provable (ToPublished.formula p) ↔ OpenTuring.Theory.ZF.Provable p :=
  ⟨fun h => by simpa only [ToPublished.roundtrip] using ToShared.provable h, ToPublished.provable⟩

theorem published_consistent_of_soundness (hs : ZF171.Statement.Theory.ArithmeticSigma1Sound) :
    ZF171.Statement.Theory.Consistent := by
  intro hb
  let φ : ZF171.Statement.Theory.SigmaFormula := .exists_ (.atom (.var 0) (.var 0) true false)
  have hbnd : φ.bound 0 := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have hrep : ZF171.Statement.Theory.RepresentsArithmetic φ .bot := by
    refine ⟨True.intro, ?_⟩
    intro V E _ _ s env _
    constructor
    · exact False.elim
    · rintro ⟨x, _, a, b, ⟨_,ha⟩, ⟨_,hb'⟩, hne⟩
      exact hne (ha.trans hb'.symm)
  have h := hs φ hbnd .bot hrep hb (fun _ => 0)
  simp [φ, ZF171.Statement.Theory.SigmaFormula.natEval, ZF171.Statement.Theory.ArithTerm.natValue] at h

section History
variable {V : Type u} (E : V → V → Prop)

private theorem numeral (n : Nat) (x : V) :
    ZF171.Statement.Arithmetic.Numeral E n x ↔ OpenTuring.SetTheory.Arithmetic.Numeral E n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [ZF171.Statement.Arithmetic.Numeral, OpenTuring.SetTheory.Arithmetic.Numeral, ih]
    rfl

private theorem bitCons (b : Bool) (x y : V) :
    ZF171.Statement.Arithmetic.BitCons E b x y ↔ OpenTuring.SetTheory.Arithmetic.BitCons E b x y := by
  simp only [ZF171.Statement.Arithmetic.BitCons, OpenTuring.SetTheory.Arithmetic.BitCons, numeral]
  rfl

private theorem move (b : Bool) (a : Action (Fin 171)) (l r l' r' : V) :
    Logic.Move E b a l r l' r' ↔ Logic.RunSemantics.Move E b a l r l' r' := by
  cases h : a.direction <;>
    simp only [Logic.Move, Logic.RunSemantics.Move, OpenTuring.SetTheory.Arithmetic.TapeMove,
      OpenTuring.Machine.Binary.Direction.ofTape, bitCons, h]

private theorem internalStep (q l r q' l' r' : V) :
    Logic.InternalStep E q l r q' l' r' ↔ Logic.RunSemantics.InternalStep E q l r q' l' r' := by
  simp only [Logic.InternalStep, Logic.RunSemantics.internalStep_iff, numeral, move]

private theorem edgeAt (qs ls rs i j : V) :
    Logic.EdgeAt E qs ls rs i j ↔ Logic.RunSemantics.EdgeAt E qs ls rs i j := by
  simp only [Logic.EdgeAt, Logic.RunSemantics.EdgeAt, OpenTuring.SetTheory.Arithmetic.EdgeAt, internalStep]
  rfl

theorem internalHalts : Logic.InternalHalts E ↔ Logic.RunSemantics.InternalHalts E := by
  simp only [Logic.InternalHalts, Logic.RunSemantics.internalHalts_iff, edgeAt, numeral, bitCons]
  rfl

end History

end ZF171.StatementTransport
