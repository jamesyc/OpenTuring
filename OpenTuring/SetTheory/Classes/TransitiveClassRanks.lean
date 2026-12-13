module
public import OpenTuring.SetTheory.Classes.TransitiveClass
public import OpenTuring.SetTheory.Rank.FoundationSemantics

public section
namespace OpenTuring.SetTheory.Classes.TransitiveClass

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines cumulativeLevel_defined mem_cumulativeLevel cumulativeLevel_mono)
open OpenTuring.FirstOrder.MembershipFragment (lower lower_eval)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => Subtype P

private noncomputable def rankFormula : SetTheorySemiformula V 2 :=
  relativize P (lower cumulativeLevelDef id Empty.elim)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem rankFormula_eval (s a : Point) :
    (rankFormula (P := P)).Eval ![s.val, a.val] id ↔ s = cumulativeLevel a := by
  have eq : (fun i : Fin 2 => (![s, a] i).val) = ![s.val, a.val] := by
    rw [Matrix.fun_eq_vec_two (fun i : Fin 2 => (![s, a] i).val)]; rfl
  have steps : (lower cumulativeLevelDef id Empty.elim).eval (· ∈ ·) ![s, a] ↔
      cumulativeLevelDef.Evalb ![s, a] := by
    simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using
      lower_eval (V := Point) cumulativeLevelDef id Empty.elim ![s, a]
  rw [rankFormula, ← eq]
  exact (relativize_eval (lower cumulativeLevelDef id Empty.elim) ![s, a]).trans
    (steps.trans (cumulativeLevel_defines.iff ![s, a]))

private theorem rank_predicate (bound : V) :
    ℒₛₑₜ-predicate[V] (fun a => a ⊆ bound → ∀ s, P s →
      (rankFormula (P := P)).Eval ![s, a] id → s = cumulativeLevel a) := by
  have bounds : ℒₛₑₜ-predicate[V] (fun a => a ⊆ bound) := by definability
  have ranks : ℒₛₑₜ-relation[V] (fun s a => (rankFormula (P := P)).Eval ![s, a] id) :=
    ⟨rankFormula, fun env => by rw [Matrix.fun_eq_vec_two env]; rfl⟩
  have classDef := TransitiveClass.defined (P := P)
  exact bounds.imp (Definable.all (R := fun e s =>
    P s → (rankFormula (P := P)).Eval ![s, e 0] id → s = cumulativeLevel (e 0))
    ((classDef.retraction ![0]).imp (ranks.imp cumulativeLevel_defined)))

private theorem cumulativeLevel_val_of_step (bound : Ordinal V) (ordinals : ∀ a : Ordinal V, a ≤ bound → P (a : V))
    (step : ∀ (β : Ordinal V) (small : β < bound),
      (cumulativeLevel (⟨β,ordinals β (le_of_lt small)⟩ : Point)).val = cumulativeLevel (β : V) →
      ∀ z ⊆ cumulativeLevel (β : V), P z)
    (α : Ordinal V) (fits : α ≤ bound) :
    (cumulativeLevel (⟨α,ordinals α fits⟩ : Point)).val = cumulativeLevel (α : V) := by
  let correct (a : V) := a ⊆ (bound : V) → ∀ s, P s →
    (rankFormula (P := P)).Eval ![s, a] id → s = cumulativeLevel a
  let indexPoint (a : Ordinal V) (below : a ≤ bound) : Point := ⟨a, ordinals a below⟩
  have read (a : Ordinal V) (h : correct a.val) (below : a ≤ bound) :
      (cumulativeLevel (indexPoint a below)).val = cumulativeLevel a.val :=
    h below _ (cumulativeLevel (indexPoint a below)).property ((rankFormula_eval _ (indexPoint a below)).mpr rfl)
  have every : ∀ a : Ordinal V, correct a.val := by
    apply transfinite_induction correct (rank_predicate (bound : V))
    intro a previous small s known graph
    have within {β : Ordinal V} (before : β < a) : β ≤ bound := (le_of_lt before).trans (show a ≤ bound from small)
    let aClass := ((ordinal_iff (indexPoint a small)).mpr a.ordinal).toOrdinal
    have same : s = (cumulativeLevel (indexPoint a small)).val :=
      congrArg Subtype.val ((rankFormula_eval ⟨s, known⟩ (indexPoint a small)).mp graph)
    rw [same]
    apply mem_ext_iff.mpr
    intro z
    rw [mem_cumulativeLevel a]
    constructor
    · intro hz
      let z' : Point := ⟨z, TransitiveClass.mem (cumulativeLevel (indexPoint a small)).property hz⟩
      obtain ⟨b, hb, below⟩ := (mem_cumulativeLevel (z := z') aClass).mp hz
      have bIn : b.val ∈ (a : V) := hb
      let β := (IsOrdinal.of_mem bIn).toOrdinal
      have bEq : b = indexPoint β (within (β := β) bIn) := Subtype.ext rfl
      have level : (cumulativeLevel b).val = cumulativeLevel b.val := by
        rw [bEq]
        exact read β (previous β bIn) (within (β := β) bIn)
      exact ⟨b.val, bIn, level ▸ (subset_iff z' (cumulativeLevel b)).mp below⟩
    · rintro ⟨b, hb, below⟩
      let β := (IsOrdinal.of_mem hb).toOrdinal
      have level : (cumulativeLevel (indexPoint β (within (β := β) hb))).val = cumulativeLevel b :=
        read β (previous β hb) (within (β := β) hb)
      let z' : Point := ⟨z,step β (lt_of_lt_of_le hb (show a ≤ bound from small)) level z below⟩
      exact (mem_cumulativeLevel (z := z') aClass).mpr
        ⟨indexPoint β (within hb),hb,(subset_iff z' _).mpr (level.symm ▸ below)⟩
  exact read α (every α) fits

/-- A transitive set model containing the named level needs only its
ordinals through the asserted bound. -/
theorem cumulativeLevel_val_through (bound : Ordinal V) (hasLevel : P (cumulativeLevel bound.val))
    (ordinals : ∀ a : Ordinal V, a ≤ bound → P a.val) (α : Ordinal V) (fits : α ≤ bound) :
    (cumulativeLevel (⟨α,ordinals α fits⟩ : Point)).val = cumulativeLevel α.val := by
  apply cumulativeLevel_val_of_step bound ordinals _ α fits
  intro β before _ z included
  exact TransitiveClass.mem hasLevel ((mem_cumulativeLevel bound).mpr ⟨β,before,included⟩)

/-- Once a transitive class contains a cumulative rank, it computes
that rank and every smaller rank correctly. The comparison is proved
by induction on the model's own ordinals. -/
theorem cumulativeLevel_val (bound : Ordinal V) (hasLevel : P (cumulativeLevel (bound : V)))
    (ordinals : ∀ a : Ordinal V, P (a : V)) (α : Ordinal V) (fits : α ≤ bound) :
    (cumulativeLevel (⟨α, ordinals α⟩ : Point)).val = cumulativeLevel (α : V) :=
  cumulativeLevel_val_through bound hasLevel (fun i _ => ordinals i) α fits

/-- An inner model that contains all subsets of its own rank at γ
agrees with the ambient ranks through γ+1. -/
theorem cumulativeLevel_val_of_no_new_subsets (γ : Ordinal V) (ords : ∀ a : Ordinal V, P (a : V))
    (closed : ∀ z ⊆ (cumulativeLevel (⟨γ,ords γ⟩ : Point)).val, P z)
    (α : Ordinal V) (fits : α ≤ γ.succ) :
    (cumulativeLevel (⟨α,ords α⟩ : Point)).val = cumulativeLevel (α : V) := by
  apply cumulativeLevel_val_of_step γ.succ (fun i _ => ords i) _ α fits
  intro β before atLevel z smaller
  let b : Point := ⟨β,ords β⟩
  let c : Point := ⟨γ,ords γ⟩
  let bo := ((ordinal_iff b).mpr β.ordinal).toOrdinal
  let co := ((ordinal_iff c).mpr γ.ordinal).toOrdinal
  have le : β ≤ γ := by
    rcases mem_succ_iff.mp (show (β : V) ∈ SetTheory.succ (γ : V) from before) with eq | lt
    · exact le_of_eq (Ordinal.ext eq)
    · exact le_of_lt lt
  have order : bo ≤ co := (subset_iff b c).mpr le
  have levels := (subset_iff (cumulativeLevel b) (cumulativeLevel c)).mp (cumulativeLevel_mono order)
  exact closed z (subset_trans (atLevel.symm ▸ smaller) levels)

end OpenTuring.SetTheory.Classes.TransitiveClass
