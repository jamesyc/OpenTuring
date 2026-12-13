module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.Hulls.FixedHullDescriptions
public import Mathlib.Logic.Equiv.Fin.Basic

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval toFormula toFormula_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def supportSlots {m : Nat} (row : Fin 8 → Fin m) : Fin 9 → SetTheorySemiterm Empty (m + 2) :=
  ![#((row 0).succ.succ), #((row 1).succ.succ), #((row 2).succ.succ), #((row 3).succ.succ),
    #((row 4).succ.succ), #((row 5).succ.succ), #((row 6).succ.succ), #((row 7).succ.succ), #0]

private def readSupport {m : Nat} (row : Fin 8 → Fin m) : SetTheorySemisentence (m + 2) :=
  (Rew.embSubsts (supportSlots row)) ▹ packedHullReadDef

private theorem readSupport_eval {m : Nat} (row : Fin 8 → Fin m) (value y : V) (params : Fin m → V) :
    (readSupport row).Eval (value :> y :> params) Empty.elim ↔
      PackedHullRead (params (row 0)) (params (row 1)) (params (row 2)) (params (row 3))
        (params (row 4)) (params (row 5)) (params (row 6)) (params (row 7)) value := by
  have operands : Semiterm.val (value :> y :> params) Empty.elim ∘ supportSlots row =
      ![params (row 0), params (row 1), params (row 2), params (row 3), params (row 4), params (row 5),
        params (row 6), params (row 7), value] := by
    funext i
    fin_cases i <;> rfl
  rw [readSupport, Semiformula.eval_embSubsts, operands]
  simpa [Semiformula.Evalb.eq_1] using
    (packedHullRead_defines (V := V)).iff
      ![params (row 0), params (row 1), params (row 2), params (row 3), params (row 4), params (row 5),
        params (row 6), params (row 7), value]

private def supportDecoders {k m : Nat} (rows : Fin k → Fin 8 → Fin m) :
    Fin (k + 1) → SetTheorySemisentence (m + 2) :=
  Fin.cases (“#0 = #1”) (fun i => readSupport (rows i))

/-- Substitute the unique hull descriptions for the parameters of a
formula while keeping its witness variable free. -/
def substituteHullDescriptions {k m : Nat} (φ : Formula (k + 1)) (rows : Fin k → Fin 8 → Fin m) : Formula (m + 1) :=
  lower ((toFormula φ).nestFormulae (supportDecoders rows)) id Empty.elim

theorem substituteHullDescriptions_eval {k m : Nat} (φ : Formula (k + 1)) (rows : Fin k → Fin 8 → Fin m)
    (params : Fin m → V) (args : Fin k → V)
    (unique : ∀ i a, PackedHullRead (params (rows i 0)) (params (rows i 1)) (params (rows i 2))
      (params (rows i 3)) (params (rows i 4)) (params (rows i 5)) (params (rows i 6)) (params (rows i 7)) a ↔ a = args i)
    (y : V) : (substituteHullDescriptions φ rows).eval (fun a b : V => a ∈ b) (Fin.cases y params) ↔
      φ.eval (fun a b : V => a ∈ b) (Fin.cases y args) := by
  have env : (Fin.cases y params : Fin (m+1) → V) = y :> params := by
    funext i
    cases i using Fin.cases <;> rfl
  refine (lower_eval _ id Empty.elim (Fin.cases y params)).trans ?_
  rw [Function.comp_id, env, Semiformula.eval_nestFormulae]
  have noFree : (y :> params) ∘ (Empty.elim : Empty → Fin (m+1)) = (Empty.elim : Empty → V) := by
    funext i
    exact i.elim
  rw [noFree]
  have decoded (read : Fin (k+1) → V) :
      (∀ i, (supportDecoders rows i).Eval (read i :> y :> params) Empty.elim) ↔ read = Fin.cases y args := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ]
    apply and_congr
    · simp [supportDecoders]
    · apply forall_congr'
      intro i
      rw [supportDecoders, Fin.cases_succ, Fin.cases_succ]
      exact (readSupport_eval (rows i) (read i.succ) y params).trans (unique i _)
  constructor
  · intro interprets
    apply (toFormula_eval φ _).mp
    exact interprets _ ((decoded _).mpr rfl)
  · intro truth read valid
    rw [(decoded read).mp valid]
    exact (toFormula_eval φ _).mpr truth

/-- The fixed hull class is closed under unique first-order definitions
over the constructible model from finitely many members of the class. -/
theorem Witness.fixed_hull_closed_under_formula {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n)) {k : Nat}
    (φ : Formula (k + 1)) (x : ConstructiblePoint X) (args : Fin k → ConstructiblePoint X)
    (belongs : ∀ i, FixedHullMember X history (args i).val)
    (defines : ∀ y : ConstructiblePoint X, φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y args) ↔ y = x) :
    FixedHullMember X history x.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  obtain ⟨support, fixed, words, nodes, codes, lengths, readings⟩ :=
    w.fixed_hull_assignment_descriptions closed states args belongs
  let γ := w.heightOrdinal.toOrdinal
  have finiteIn (n : Nat) : (n : Point) ∈ C := by
    change (n : Point).val ∈ X
    have cast : (n : Point).val = (n : V) := TransitiveClass.ofNat_val n
    rw [cast, w.carrier]
    exact cumulativeLevel_mono (le_of_lt γ.lt_succ) _ (w.naturals_below_height _ (ofNat_mem_ω n))
  let fields (i : Fin k) : Fin 6 → Point := ![((i.castAdd k).val : Point), ((Fin.natAdd k i).val : Point),
    words i, nodes i, codes i, lengths i]
  have fieldsIn (i : Fin k) (tag : Fin 6) : fields i tag ∈ C := by
    obtain ⟨wIn, iIn, cIn, nIn, _, _⟩ := readings i
    fin_cases tag
    · exact finiteIn (i.castAdd k).val
    · exact finiteIn (Fin.natAdd k i).val
    · exact wIn
    · exact iIn
    · exact cIn
    · exact nIn
  let split : Fin k × Fin 6 ≃ Fin (k * 6) := finProdFinEquiv
  let payload (j : Fin (k * 6)) : Point := fields (split.symm j).1 (split.symm j).2
  let params : Fin (2 + k * 6) → Point := Fin.append ![C,support] payload
  let headSlots (j : Fin 2) : Fin (2 + k * 6) := j.castAdd (k * 6)
  let row (i : Fin k) : Fin 8 → Fin (2 + k * 6) := Fin.append headSlots (fun t => Fin.natAdd 2 (split (i,t)))
  have reads (i : Fin k) : (fun j => params (row i j)) = Fin.append ![C,support] (fields i) := by
    funext j
    refine Fin.addCases (m := 2) (n := 6) (fun t => ?_) (fun t => ?_) j
    · simp [row, params, headSlots, Fin.append_left]
    · simp [row, params, payload, Fin.append_right, split.symm_apply_apply]
  have description (i : Fin k) (y : Point) : PackedHullRead (params (row i 0)) (params (row i 1))
      (params (row i 2)) (params (row i 3)) (params (row i 4)) (params (row i 5))
      (params (row i 6)) (params (row i 7)) y ↔ y = args i := by
    have fieldRead (j : Fin 8) := congrFun (reads i) j
    rw [fieldRead 0, fieldRead 1, fieldRead 2, fieldRead 3, fieldRead 4, fieldRead 5, fieldRead 6, fieldRead 7]
    change PackedHullRead C support ((i.castAdd k).val : Point) ((Fin.natAdd k i).val : Point)
      (words i) (nodes i) (codes i) (lengths i) y ↔ y = args i
    obtain ⟨_, _, _, _, given, unique⟩ := readings i
    exact ⟨unique y, fun eq => eq.symm ▸ given⟩
  let D := insert support (insert C C)
  have inD (j : Fin (2 + k * 6)) : params j ∈ D := by
    refine Fin.addCases (m := 2) (n := k * 6) (fun t => ?_) (fun t => ?_) j
    · change Fin.append ![C,support] payload (t.castAdd (k * 6)) ∈ D
      rw [Fin.append_left]
      fin_cases t
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl)))
      · exact mem_insert.mpr (.inl rfl)
    · change Fin.append ![C,support] payload (Fin.natAdd 2 t) ∈ D
      rw [Fin.append_right]
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (fieldsIn (split.symm t).1 (split.symm t).2))))
  let actual : Fin (2 + k * 6) → OpenTuring.SetTheory.Coding.AssignmentCode.Domain (fun a b : V => a ∈ b) D.val :=
    fun i => ⟨(params i).val, inD i⟩
  let formula := substituteHullDescriptions φ row
  have identifies (y : Point) : formula.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y params) ↔ y = x :=
    (substituteHullDescriptions_eval φ row params args (fun i y => description i y) y).trans (defines y)
  obtain ⟨δ, indexFixed, member⟩ := w.fixed_stage_hull_of_formula closed clock pairs onto states formula support x actual identifies
  let index : Point := ⟨δ, OpenTuring.SetTheory.Classes.ordinal_in_class X δ⟩
  let S := OpenTuring.SetTheory.Classes.relativeConstructibleStage C index
  have transitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have stage : S.val = OpenTuring.SetTheory.Classes.relativeConstructibleStage X δ.val :=
    TransitiveClass.stage_val_at_ambient_ordinal C transitive (OpenTuring.SetTheory.Classes.ordinal_in_class X) δ
  refine ⟨δ.val, support.val, indexFixed, fixed, ?_⟩
  have actualHull : x.val ∈ (definableHull D S).val := member
  have readD : D.val = insert support.val (insert X X) := fixed_hull_support_val C support
  simpa only [definableHull_val, stage, readD] using actualHull

end OpenTuring.Theory.I0.Iteration
