module
public import OpenTuring.Arithmetic.TapeReflection
public import OpenTuring.Arithmetic.FiniteLookup
@[expose] public section

namespace OpenTuring.Arithmetic.Machine
open OpenTuring.Machine.Packed
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def mapControl (f : M → M) (code : M) : M :=
  encode (f (π₁ code)) (π₁ (π₂ code)) (π₂ (π₂ code))

@[simp] theorem mapControl_encode (f : M → M) (q l r : M) :
    mapControl f (encode q l r) = encode (f q) l r := by
  simp [mapControl,encode]

theorem mapControl_definable (f : M → M) (defined : 𝚺ᴬ₁-Function₁ f) :
    𝚺ᴬ₁-Function₁ (mapControl f) := by
  unfold mapControl encode
  definability

/-- State quotients preserve internal computations whenever the finite rows agree. -/
theorem mapControl_tick {sourceFormat targetFormat : RowFormat}
    {source : Machine sourceFormat} {target : Machine targetFormat} (f : M → M) (standard : Nat → Nat)
    (casts : ∀ q : Nat, f (q : M) = (standard q : M))
    (active : ∀ q, q < (source.workingStates : M) ↔ f q < (target.workingStates : M))
    (rows : ∀ (q : Fin source.workingStates) (b : Bool),
      RowFormat.decode (target.table.lookup (2*standard q.val+b.toNat)) =
        let row := RowFormat.decode (source.rowCode q b)
        {row with next := standard row.next}) (code : M) :
    mapControl f (tick source code) = tick target (mapControl f code) := by
  by_cases live : π₁ code < (source.workingStates : M)
  · obtain ⟨q,state⟩ := (lt_numeral_iff (n := source.workingStates)).mp
      (show π₁ code < ORingStructure.numeral source.workingStates by
        simpa only [numeral_eq_natCast] using live)
    rw [numeral_eq_natCast] at state
    obtain ⟨b,parts⟩ := pushBit_split (π₂ (π₂ code))
    let l := π₁ (π₂ code)
    let r := divIn (π₂ (π₂ code)) 2
    have input : code = encode (q.val : M) l (pushBit b r) := by
      simp [l,r,encode,parts,← state]
    have targetLive : standard q.val < target.workingStates := by
      have h := (active (q.val : M)).mp (by exact_mod_cast q.isLt)
      rw [casts] at h
      exact_mod_cast h
    let row := RowFormat.decode (source.rowCode q b)
    rw [input,mapControl_encode,casts,tick_row source q b,
      tick_row target ⟨standard q.val,targetLive⟩ b]
    have rowEq := rows q b
    change RowFormat.decode (target.table.lookup (2*standard q.val+b.toNat)) =
      {row with next := standard row.next} at rowEq
    simp only [Machine.rowCode,rowEq]
    change mapControl f (if row.right then _ else _) = if row.right then _ else _
    cases row.right <;> simp only [Bool.false_eq_true,↓reduceIte,fromLeft,mapControl_encode,casts]
    all_goals rfl
  · have stopped : ¬π₁ (mapControl f code) < (target.workingStates : M) := by
      simpa only [mapControl,encode,Arithmetic.pi₁_pair] using mt (active (π₁ code)).mpr live
    simp only [tick,live,stopped,↓reduceIte]

end OpenTuring.Arithmetic.Machine
