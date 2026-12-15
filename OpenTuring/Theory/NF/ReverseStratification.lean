module
public import OpenTuring.Logic.StratificationCertificate

/-! A finite conversion from ordinary type labels to the reverse singleton
counts used by the finite NF comprehension compiler. Binder annotations are
retained in syntax, so the conversion is structural and executable. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
namespace TypeAnnotatedFormula

def ReverseValid (labels : List Nat) : TypeAnnotatedFormula → Prop
  | .bot => True
  | .mem i j => i < labels.length ∧ j < labels.length ∧ labels.getD i 0 = labels.getD j 0 + 1
  | .eq i j => i < labels.length ∧ j < labels.length ∧ labels.getD i 0 = labels.getD j 0
  | .and p q | .or p q | .imp p q => ReverseValid labels p ∧ ReverseValid labels q
  | .all type body | .ex type body => ReverseValid (type.toNat :: labels) body

theorem ReverseValid.bound {p : TypeAnnotatedFormula} {labels : List Nat}
    (valid : p.ReverseValid labels) : Bound p.formula labels.length := by
  induction p generalizing labels with
  | bot => trivial
  | mem i j | eq i j => exact ⟨valid.1,valid.2.1⟩
  | and p q hp hq | or p q hp hq | imp p q hp hq => exact ⟨hp valid.1,hq valid.2⟩
  | all type body ih | ex type body ih => exact ih valid

def maximum : TypeAnnotatedFormula → Int
  | .bot | .mem _ _ | .eq _ _ => 0
  | .and p q | .or p q | .imp p q => max p.maximum q.maximum
  | .all type body | .ex type body => max type body.maximum

def reverse (ceiling : Int) : TypeAnnotatedFormula → TypeAnnotatedFormula
  | .bot => .bot
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .and p q => .and (p.reverse ceiling) (q.reverse ceiling)
  | .or p q => .or (p.reverse ceiling) (q.reverse ceiling)
  | .imp p q => .imp (p.reverse ceiling) (q.reverse ceiling)
  | .all type body => .all (ceiling-type) (body.reverse ceiling)
  | .ex type body => .ex (ceiling-type) (body.reverse ceiling)

theorem formula_reverse (p : TypeAnnotatedFormula) (ceiling : Int) :
    (p.reverse ceiling).formula = p.formula := by
  induction p <;> simp only [reverse,formula, *]

def reverseLabels (ceiling : Int) (labels : List Int) : List Nat :=
  labels.map (fun t => (ceiling-t).toNat)

theorem reverseLabels_getD (ceiling : Int) (labels : List Int) (i : Nat)
    (within : i < labels.length) :
    (reverseLabels ceiling labels).getD i 0 = (ceiling-labels.getD i 0).toNat := by
  induction labels generalizing i with
  | nil => exact (Nat.not_lt_zero _ within).elim
  | cons t labels ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ within)

theorem getD_le {labels : List Int} {ceiling : Int} (allBelow : ∀ t ∈ labels, t ≤ ceiling)
    {i : Nat} (within : i < labels.length) : labels.getD i 0 ≤ ceiling := by
  induction labels generalizing i with
  | nil => exact (Nat.not_lt_zero _ within).elim
  | cons t labels ih =>
    cases i with
    | zero => exact allBelow t (.head _)
    | succ i => exact ih (fun t h => allBelow t (.tail _ h)) (Nat.lt_of_succ_lt_succ within)

theorem reverse_valid (p : TypeAnnotatedFormula) (labels : List Int) (ceiling : Int)
    (checked : p.check labels = true) (bindersBelow : p.maximum ≤ ceiling)
    (labelsBelow : ∀ t ∈ labels, t ≤ ceiling) :
    (p.reverse ceiling).ReverseValid (reverseLabels ceiling labels) := by
  induction p generalizing labels with
  | bot => trivial
  | mem i j =>
    have h := of_decide_eq_true checked
    have first := getD_le labelsBelow h.1
    have second := getD_le labelsBelow h.2.1
    refine ⟨by simpa only [reverseLabels,List.length_map] using h.1,
      by simpa only [reverseLabels,List.length_map] using h.2.1,?_⟩
    rw [reverseLabels_getD _ _ _ h.1,reverseLabels_getD _ _ _ h.2.1]
    have typed : labels.getD i 0 + 1 = labels.getD j 0 := h.2.2
    omega
  | eq i j =>
    have h := of_decide_eq_true checked
    refine ⟨by simpa only [reverseLabels,List.length_map] using h.1,
      by simpa only [reverseLabels,List.length_map] using h.2.1,?_⟩
    rw [reverseLabels_getD _ _ _ h.1,reverseLabels_getD _ _ _ h.2.1]
    exact congrArg (fun t : Int => (ceiling-t).toNat) h.2.2
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    have checks : p.check labels = true ∧ q.check labels = true := by
      simpa only [check,Bool.and_eq_true] using checked
    have below : p.maximum ≤ ceiling ∧ q.maximum ≤ ceiling := by
      change max p.maximum q.maximum ≤ ceiling at bindersBelow
      omega
    exact ⟨hp labels checks.1 below.1 labelsBelow,hq labels checks.2 below.2 labelsBelow⟩
  | all type body ih | ex type body ih =>
    have below : type ≤ ceiling ∧ body.maximum ≤ ceiling := by
      change max type body.maximum ≤ ceiling at bindersBelow
      omega
    exact ih (type::labels) checked below.2 (fun t member =>
      (List.mem_cons.mp member).elim (fun same => same ▸ below.1) (labelsBelow t))

def labelsMaximum : List Int → Int
  | [] => 0
  | t::labels => max t (labelsMaximum labels)

theorem le_labelsMaximum {labels : List Int} {t : Int} (member : t ∈ labels) : t ≤ labelsMaximum labels := by
  induction labels with
  | nil => cases member
  | cons a labels ih =>
    rcases List.mem_cons.mp member with rfl | h
    · change t ≤ max t (labelsMaximum labels)
      omega
    · have below := ih h
      change t ≤ max a (labelsMaximum labels)
      omega

theorem reverse_valid_auto (p : TypeAnnotatedFormula) (labels : List Int) (checked : p.check labels = true) :
    (p.reverse (max p.maximum (labelsMaximum labels))).ReverseValid
      (reverseLabels (max p.maximum (labelsMaximum labels)) labels) :=
  p.reverse_valid labels _ checked (by omega) (fun _ h => by
    have below := le_labelsMaximum h
    omega)

end TypeAnnotatedFormula
end OpenTuring.Theory.NF
