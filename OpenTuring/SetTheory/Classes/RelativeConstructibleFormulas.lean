module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleClosure
public import OpenTuring.SetTheory.Classes.TransitiveClass

/-! Relativization of ordinary set formulas to a relative constructible class. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

abbrev ConstructiblePoint (X : V) := {x : V // RelativeConstructible X x}

instance {X : V} : TransitiveClass (RelativeConstructible X) where
  mem := class_mem
  defined := by
    have relation := (relativeConstructible_defines (V := V)).to_definable
    definability

instance {X : V} : TransitiveClass.ContainsOmega (RelativeConstructible X) :=
  ⟨ordinal_in_class X (Ordinal.ω (V := V))⟩

/-- The distinguished class point representing the hierarchy's base set. -/
def basePoint (X : V) : ConstructiblePoint X := ⟨X, base_in_class X⟩

def includeStage (X : V) (a : Ordinal V) :
    StagePoint (relativeConstructibleStage X (a : V)) → ConstructiblePoint X :=
  fun x => ⟨x.val, ⟨a, a.ordinal, x.property⟩⟩

def guard (X : V) (n : Nat) : SetTheorySemiformula V (n + 1) :=
  (Rew.embSubsts (![&X, #0] : Fin 2 → SetTheorySemiterm V (n + 1))) ▹ relativeConstructibleDef

/-- Keep the atomic formulas, and restrict quantifiers to class points. -/
def relativize (X : V) : {n : Nat} → SetTheorySemisentence n → SetTheorySemiformula V n
  | _, .rel r ts => (Rew.rewriteMap Empty.elim) ▹ (Semiformula.rel r ts)
  | _, .nrel r ts => (Rew.rewriteMap Empty.elim) ▹ (Semiformula.nrel r ts)
  | _, .verum => .verum
  | _, .falsum => .falsum
  | _, .and p q => .and (relativize X p) (relativize X q)
  | _, .or p q => .or (relativize X p) (relativize X q)
  | n, .exs p => .exs (guard X n ⋏ relativize X p)
  | n, .all p => .all (guard X n 🡒 relativize X p)

instance (X : V) : Nonempty (ConstructiblePoint X) := ⟨basePoint X⟩

private theorem eval_guard (X : V) {n : Nat} (v : Fin (n + 1) → V) :
    (guard X n).Eval v id ↔ RelativeConstructible X (v 0) := by
  simp [guard, Semiformula.eval_embSubsts, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const, relativeConstructible_defines.iff]

private theorem term_val (X : V) {n : Nat} (t : SetTheorySemiterm Empty n)
    (v : Fin n → ConstructiblePoint X) :
    (t.val v Empty.elim).val = t.val (Subtype.val ∘ v) Empty.elim := by
  cases t with
  | bvar => rfl
  | fvar x => nomatch x
  | func r _ => nomatch r

theorem relativize_eval (X : V) {n : Nat} (φ : SetTheorySemisentence n)
    (v : Fin n → ConstructiblePoint X) :
    (relativize X φ).Eval (Subtype.val ∘ v) id ↔ φ.Evalb v := by
  induction φ with
  | verum | falsum => rfl
  | rel r ts =>
    rw [relativize, Semiformula.eval_rewriteMap]
    cases r with
    | eq =>
      change (ts 0).val (Subtype.val ∘ v) Empty.elim = (ts 1).val (Subtype.val ∘ v) Empty.elim ↔
        (ts 0).val v Empty.elim = (ts 1).val v Empty.elim
      rw [← term_val, ← term_val]
      exact Subtype.ext_iff.symm
    | mem =>
      change (ts 0 |>.val (Subtype.val ∘ v) Empty.elim) ∈ (ts 1 |>.val (Subtype.val ∘ v) Empty.elim) ↔
        (ts 0 |>.val v Empty.elim).val ∈ (ts 1 |>.val v Empty.elim).val
      simp only [term_val]
  | nrel r ts =>
    rw [relativize, Semiformula.eval_rewriteMap]
    apply not_congr
    cases r with
    | eq =>
      change (ts 0).val (Subtype.val ∘ v) Empty.elim = (ts 1).val (Subtype.val ∘ v) Empty.elim ↔
        (ts 0).val v Empty.elim = (ts 1).val v Empty.elim
      rw [← term_val, ← term_val]
      exact Subtype.ext_iff.symm
    | mem =>
      change (ts 0 |>.val (Subtype.val ∘ v) Empty.elim) ∈ (ts 1 |>.val (Subtype.val ∘ v) Empty.elim) ↔
        (ts 0 |>.val v Empty.elim).val ∈ (ts 1 |>.val v Empty.elim).val
      simp only [term_val]
  | and _ _ hp hq => exact and_congr (hp v) (hq v)
  | or _ _ hp hq => exact or_congr (hp v) (hq v)
  | exs p ih =>
    change (∃ x : V, (guard X _).Eval (x :> Subtype.val ∘ v) id ∧
      (relativize X p).Eval (x :> Subtype.val ∘ v) id) ↔
      ∃ x : ConstructiblePoint X, p.Evalb (x :> v)
    simp only [eval_guard, Matrix.cons_val_zero]
    have read (x : ConstructiblePoint X) := ih (x :> v)
    simp only [Matrix.comp_vecCons''] at read
    exact ⟨fun ⟨x, inside, h⟩ => ⟨⟨x, inside⟩, (read ⟨x, inside⟩).mp h⟩,
      fun ⟨x, h⟩ => ⟨x.val, x.property, (read x).mpr h⟩⟩
  | all p ih =>
    change (∀ x : V, (guard X _ 🡒 relativize X p).Eval (x :> Subtype.val ∘ v) id) ↔
      ∀ x : ConstructiblePoint X, p.Evalb (x :> v)
    simp only [LogicalConnective.HomClass.map_imply, eval_guard, Matrix.cons_val_zero]
    have read (x : ConstructiblePoint X) := ih (x :> v)
    simp only [Matrix.comp_vecCons''] at read
    exact ⟨fun law x => (read x).mp (law x.val x.property),
      fun law x inside => (read ⟨x, inside⟩).mpr (law ⟨x, inside⟩)⟩

end OpenTuring.SetTheory.Classes
