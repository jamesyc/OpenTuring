module
public import OpenTuring.Theory.ZF.Independence.Theory.Definitions
public import OpenTuring.Calculus.SevenHead.Internal.Derivation
public import OpenTuring.Arithmetic.Presentation.PaddingProof
public import OpenTuring.Arithmetic.Interpretation.Marker

@[expose] public section
/-! # The internal premise

In a model `V` of PA, the axioms of `U ι` have C-proofs: a padded axiom `θ ⋏ ⊤ⁿ` comes with
a trace of `chiS 0 θ`, and `⊤ⁿ` and conjunction are handled by the kernel; the marker axiom
is a standard sentence, so its C-proof in `ℕ` lifts to `V`. -/
namespace OpenTuring.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Interpretation
open OpenTuring.Arithmetic.Padding
open OpenTuring.Internal (cneg cand)
open OpenTuring.Internal.Tait (chiS)
open OpenTuring.Calculus.SevenHead.Generic OpenTuring.Calculus.SevenHead.Generic.Logic

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma chiS_and {m p q : V} (hp : IsUFormula ℒₛₑₜ p) (hq : IsUFormula ℒₛₑₜ q) :
    chiS m (p ^⋏ q) = cand (chiS m p) (chiS m q) := by
  simp [chiS, OpenTuring.Internal.Tait.tr_and hp hq, OpenTuring.Internal.Tait.posPair]

lemma chiS_verum (m : V) : chiS m (^⊤ : V) = cneg 1 := by
  simp [chiS, OpenTuring.Internal.Tait.tr_verum, OpenTuring.Internal.Tait.posPair]

/-- The kernel read through `D`. -/
noncomputable abbrev KL : OpenTuring.Internal.Tait.IntLogic V := (provRules (M := V)).intLogic

lemma D_iff_S (x : V) : D.val.Evalb ![x] ↔ (KL (V := V)).S.Prov x :=
  ((KL (V := V)).prov_iff x).symm

lemma D_cand {a b : V} (ha : D.val.Evalb ![a]) (hb : D.val.Evalb ![b]) :
    D.val.Evalb ![cand a b] := by
  rw [D_iff_S] at ha hb ⊢
  have := (Ctx.andIntro (S := (KL (V := V)).S.toLogic) (Γ := []) (.thm ha) (.thm hb)).empty
  simpa using this

lemma D_top : D.val.Evalb ![(cneg 1 : V)] := by
  rw [D_iff_S]
  simpa [cneg] using (KL (V := V)).S.toLogic.identity 1

lemma D_verums : ∀ n : V, D.val.Evalb ![chiS 0 (qqVerums n)] := by
  have h : ∀ n : V, (KL (V := V)).Pr (chiS 0 (qqVerums n)) := by
    intro n
    induction n using ISigma1.sigma1_succ_induction
    · definability
    · show (KL (V := V)).Pr (chiS 0 (qqVerums 0))
      rw [qqVerums_zero, chiS_verum]; exact D_top
    · rename_i n ih
      rw [qqVerums_succ, chiS_and (by simp) (IsSemiformula.qqVerums (n := 0) n).isUFormula,
        chiS_verum]
      exact D_cand D_top ih
  exact h

/-- Padded C-theorems have C-proofs at every offset. -/
lemma D_craig {p : V} (hp : CraigR ℒₛₑₜ OpenTuring.Arithmetic.CodeFunction.identity p) (m : V) : D.val.Evalb ![chiS m p] := by
  obtain ⟨s, -, n, -, rfl, hs, -, hsh, ht, hm⟩ := hp
  have hsu : IsUFormula ℒₛₑₜ s := hs.isUFormula
  have hvu : IsUFormula ℒₛₑₜ (qqVerums n : V) := (IsSemiformula.qqVerums (n := 0) n).isUFormula
  rw [OpenTuring.Internal.Tait.chiS_closed (by simp [hsu, hvu]) hsh m, chiS_and hsu hvu]
  exact D_cand ((D_iff _).mpr ⟨n, ht, hm⟩) (D_verums n)

/-- A standard C-theorem is a `D`-theorem of `V`. -/
lemma D_of_nat {x : ℕ} (h : CProv x) : D.val.Evalb ![(x : V)] :=
  OpenTuring.Internal.prov_of_nat x h


end

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (ι : Interp ℒₛₑₜ)

/-- `U` derives the translations of `T`'s axioms from the marker. -/
theorem axStep : AxStep ι (theoryT ι) theoryU V := by
  intro p hp ε he
  obtain ⟨s, -, n, -, rfl, hs, hssh, -, ht, hm⟩ := (mem_craig_iff ℒₒᵣ (OpenTuring.Arithmetic.Interpretation.codeFunction ι) p).mp hp
  have hK : IsFormula ℒₛₑₜ (kax ι s) := kax_formula ι hs
  have hv : IsFormula ℒₛₑₜ (qqVerums n : V) := IsSemiformula.qqVerums n
  have hKsh : shift ℒₛₑₜ (kax ι s) = kax ι s := kax_shift ι hs hssh
  have hq : kax ι s ^⋏ qqVerums n ∈ theoryU.Δ₁Class (V := V) := by
    refine (mem_craig_iff ℒₛₑₜ OpenTuring.Arithmetic.CodeFunction.identity _).mpr ⟨kax ι s, (lt_K!_left _ _).le, n,
      le_trans (le_qqVerums n) (lt_K!_right _ _).le, rfl, hK, hKsh, ?_, ht, hm⟩
    simp [hK.isUFormula, hv.isUFormula, hKsh, shift_verums]
  have hM : IsFormula ℒₛₑₜ (markAt ι ε) := markAt_semiformula ι he
  have hJ : IsFormula ℒₛₑₜ (J ι ε 0 s) := J_semiformula ι 0 s hs ε he
  have hS : IsFormulaSet ℒₛₑₜ (insert (neg ℒₛₑₜ (markAt ι ε)) (insert (J ι ε 0 s) (0 : V))) :=
    pair_formulaSet (IsSemiformula.neg_iff.mpr hM) hJ
  have hJs := derivable_of_kax' ι hs he (derivable_of_padded hK hv hS hq)
  have eJ : J ι ε 0 (s ^⋏ qqVerums n) = J ι ε 0 s ^⋏ qqVerums n := by
    rw [J_and hs.isUFormula (IsSemiformula.qqVerums (n := 0) n).isUFormula, J_verums]
  rw [eJ]
  have hJv : IsFormula ℒₛₑₜ (J ι ε 0 s ^⋏ qqVerums n) := by simp [hJ, hv]
  have hT : IsFormulaSet ℒₛₑₜ (insert (neg ℒₛₑₜ (markAt ι ε))
      (insert (J ι ε 0 s ^⋏ qqVerums n) (0 : V))) :=
    pair_formulaSet (IsSemiformula.neg_iff.mpr hM) hJv
  refine Derivable.and_m (p := J ι ε 0 s) (q := qqVerums n) (by simp) ?_ (derivable_verums hT n)
  refine Derivable.wk (insert_formulaSet hJ hT) ?_ hJs
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · simp
  · rcases mem_bitInsert_iff.mp hy with rfl | hy
    · simp
    · simp at hy


end

end OpenTuring.Halting
