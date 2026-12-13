module
public import I0_387.Source.ProofTranslation
public import I0_387.Source.SetSyntax

@[expose] public section

namespace I0_387Native.NamedTransport

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.Internal.Tait
open I0_387.Source (put)

inductive NamedFormula where
  | truth
  | falsity
  | mem (x y : Nat)
  | equal (x y : Nat)
  | imp (left right : NamedFormula)
  | all (label : Nat) (body : NamedFormula)
  deriving DecidableEq

namespace NamedFormula

noncomputable def code : NamedFormula → Nat
  | .truth => 0
  | .falsity => 1
  | .mem x y => OpenTuring.Internal.mem x y
  | .equal x y => OpenTuring.Internal.eqc x y
  | .imp a b => OpenTuring.Internal.imp a.code b.code
  | .all x a => OpenTuring.Internal.all x a.code

def labels : NamedFormula → List Nat
  | .truth | .falsity => []
  | .mem x y | .equal x y => [x,y]
  | .imp p q => p.labels ++ q.labels
  | .all x p => x :: p.labels

def changeFree (before after : Nat) : NamedFormula → NamedFormula
  | .truth => .truth
  | .falsity => .falsity
  | .mem x y => .mem (if x = before then after else x) (if y = before then after else y)
  | .equal x y => .equal (if x = before then after else x) (if y = before then after else y)
  | .imp p q => .imp (changeFree before after p) (changeFree before after q)
  | .all x p => if x = before then .all x p else .all x (changeFree before after p)

def binders : NamedFormula → List Nat
  | .truth | .falsity | .mem _ _ | .equal _ _ => []
  | .imp p q => p.binders ++ q.binders
  | .all x p => x :: p.binders

theorem changeFree_binders (f : NamedFormula) (x y : Nat) :
    (f.changeFree x y).binders = f.binders := by
  induction f with
  | imp p q hp hq => simp [changeFree, binders, hp, hq]
  | all a p ih => by_cases h : a = x <;> simp [changeFree, binders, h, ih]
  | _ => rfl

theorem mem_labels_changeFree {f : NamedFormula} {x y a : Nat} :
    a ∈ (f.changeFree x y).labels → a ∈ f.labels ∨ a = y := by
  induction f with
  | truth | falsity => simp [changeFree, labels]
  | mem u v | equal u v =>
    simp [changeFree, labels]
    by_cases hu : u = x <;> by_cases hv : v = x <;> simp [hu, hv] <;> omega
  | imp p q hp hq =>
    simp only [changeFree, labels, List.mem_append]
    rintro (left | right)
    · exact (hp left).elim (fun h => .inl (.inl h)) Or.inr
    · exact (hq right).elim (fun h => .inl (.inr h)) Or.inr
  | all u p ih =>
    by_cases h : u = x
    · simp only [changeFree, h, ite_true]
      exact Or.inl
    · simp only [changeFree, h, ite_false, labels, List.mem_cons]
      rintro (rfl | inBody)
      · exact .inl (.inl rfl)
      · exact (ih inBody).elim (fun found => .inl (.inr found)) Or.inr

theorem changeFree_removes {x y : Nat} (f : NamedFormula) (different : x ≠ y) (noBinder : x ∉ f.binders) :
    x ∉ (f.changeFree x y).labels := by
  induction f with
  | truth | falsity => simp [changeFree, labels]
  | mem a b | equal a b =>
    simp [changeFree, labels]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb, different] <;> omega
  | imp p q hp hq =>
    simp only [binders, List.mem_append, not_or] at noBinder
    simp [changeFree, labels, hp noBinder.1, hq noBinder.2]
  | all a p ih =>
    simp only [binders, List.mem_cons, not_or] at noBinder
    simp [changeFree, labels, (Ne.symm noBinder.1), noBinder.1, ih noBinder.2]

set_option maxHeartbeats 1400000 in
/-- Capture-avoiding substitution changes a binder after its old
label has been removed from the nested binders. -/
def standardize (names : Nat → Nat) (depth : Nat) : NamedFormula → NamedFormula
  | .imp p q => .imp (standardize names depth p) (standardize names depth q)
  | .all x p => .all (names depth) ((standardize names (depth + 1) p).changeFree x (names depth))
  | p => p

theorem standardized_binders {f : NamedFormula} {names : Nat → Nat} {depth a : Nat}
    (member : a ∈ (f.standardize names depth).binders) :
    ∃ i ≥ depth, a = names i := by
  induction f generalizing depth with
  | imp p q ihP ihQ =>
    rcases List.mem_append.mp member with left | right
    · exact ihP left
    · exact ihQ right
  | all x p ih =>
    simp only [standardize, binders, changeFree_binders, List.mem_cons] at member
    rcases member with here | later
    · exact ⟨depth, le_rfl, here⟩
    · obtain ⟨i, le, eq⟩ := ih later
      exact ⟨i, by omega, eq⟩
  | _ => simp [standardize, binders] at member

theorem standardized_labels {f : NamedFormula} {names : Nat → Nat} {depth a : Nat}
    (member : a ∈ (f.standardize names depth).labels) :
    a ∈ f.labels ∨ ∃ i ≥ depth, a = names i := by
  induction f generalizing depth with
  | imp p q ihP ihQ =>
    rcases List.mem_append.mp member with left | right
    · exact (ihP left).elim (fun h => .inl (List.mem_append_left _ h)) Or.inr
    · exact (ihQ right).elim (fun h => .inl (List.mem_append_right _ h)) Or.inr
  | all x p ih =>
    simp only [standardize, labels, List.mem_cons] at member
    rcases member with here | later
    · exact .inr ⟨depth,le_rfl,here⟩
    · rcases mem_labels_changeFree later with smaller | here
      · rcases ih smaller with old | ⟨i,deep,eq⟩
        · exact .inl (List.mem_cons_of_mem _ old)
        · exact .inr ⟨i,by omega,eq⟩
      · exact .inr ⟨depth,le_rfl,here⟩
  | _ => exact .inl member

set_option maxHeartbeats 1400000 in
def relabel (names : Nat → Nat) (depth : Nat) (env : Nat → Nat) : NamedFormula → NamedFormula
  | .truth => .truth
  | .falsity => .falsity
  | .mem x y => .mem (env x) (env y)
  | .equal x y => .equal (env x) (env y)
  | .imp p q => .imp (relabel names depth env p) (relabel names depth env q)
  | .all x p => .all (names depth) (relabel names (depth+1) (put env x (names depth)) p)

theorem relabel_congr {names : Nat → Nat} {d : Nat} {s t : Nat → Nat} (f : NamedFormula)
    (agrees : ∀ i ∈ f.labels, s i = t i) : f.relabel names d s = f.relabel names d t := by
  induction f generalizing d s t with
  | truth | falsity => rfl
  | mem x y | equal x y =>
    simp only [relabel]
    rw [agrees x (by simp [labels]), agrees y (by simp [labels])]
  | imp p q ihP ihQ =>
    simp only [relabel]
    rw [ihP (fun i h => agrees i (List.mem_append_left _ h)),
      ihQ (fun i h => agrees i (List.mem_append_right _ h))]
  | all x p ih =>
    simp only [relabel]
    apply congrArg (NamedFormula.all (names d))
    apply ih
    intro i h
    have before := agrees i (List.mem_cons_of_mem _ h)
    unfold put
    rw [before]

theorem relay_changeFree {names env : Nat → Nat} {d x y : Nat}
    (different : ∀ i ≥ d, names i ≠ x) (f : NamedFormula) :
    (f.relabel names d env).changeFree x y =
      f.relabel names d (fun i => if env i = x then y else env i) := by
  induction f generalizing d env with
  | imp p q ihP ihQ => simp [relabel, changeFree, ihP different, ihQ different]
  | all a p ih =>
    have apart := different d le_rfl
    have deep : ∀ i ≥ d+1, names i ≠ x := fun i hi => different i (by omega)
    simp only [relabel, changeFree, apart, ite_false]
    rw [ih deep]
    congr 2
    funext b
    by_cases tagged : b = a <;> simp [put, tagged, apart]
  | _ => rfl

theorem standardize_eq_relabel (f : NamedFormula) (names : Nat → Nat) (d : Nat)
    (fresh : ∀ i, names i ∉ f.labels) :
    f.standardize names d = f.relabel names d id := by
  induction f generalizing d with
  | imp p q ihP ihQ =>
    simp only [standardize, relabel]
    rw [ihP _ (fun i h => fresh i (List.mem_append_left _ h)),
      ihQ _ (fun i h => fresh i (List.mem_append_right _ h))]
  | all x p ih =>
    have differs (i : Nat) : names i ≠ x := fun eq => fresh i (eq ▸ List.mem_cons_self)
    simp only [standardize, relabel]
    rw [ih _ (fun i h => fresh i (List.mem_cons_of_mem _ h)),
      relay_changeFree (fun i _ => differs i)]
    rfl
  | _ => rfl

def toSet {ξ : Type} {n : Nat} (terms : Nat → Semiterm ℒₛₑₜ ξ n) :
    NamedFormula → Semiformula ℒₛₑₜ ξ n
  | .truth => ⊤
  | .falsity => ⊥
  | .mem a b => .rel Language.Set.Rel.mem ![terms a,terms b]
  | .equal a b => .rel Language.Set.Rel.eq ![terms a,terms b]
  | .imp a b => toSet terms a 🡒 toSet terms b
  | .all a b => ∀¹ toSet (I0_387.Source.SetSyntax.bindTerms terms a) b

noncomputable def termLabel {n : Nat} (bound offset : Nat) (term : SyntacticSemiterm ℒₛₑₜ n) : Nat :=
  vlab bound offset (⌜term⌝ : Nat)

def freeLabels : NamedFormula → List Nat
  | .truth | .falsity => []
  | .mem x y | .equal x y => [x, y]
  | .imp a b => a.freeLabels ++ b.freeLabels
  | .all x a => a.freeLabels.filter (· != x)

@[simp] theorem freeLabels_all {i x : Nat} {f : NamedFormula} :
    i ∈ (.all x f : NamedFormula).freeLabels ↔ i ∈ f.freeLabels ∧ i ≠ x := by
  simp [freeLabels]

def closeOver (labels : List Nat) (f : NamedFormula) : NamedFormula :=
  labels.foldr NamedFormula.all f

theorem closeOver_freeLabels {i : Nat} (names : List Nat) (f : NamedFormula) :
    i ∈ (f.closeOver names).freeLabels ↔ i ∈ f.freeLabels ∧ i ∉ names := by
  induction names with
  | nil => simp [closeOver]
  | cons x xs ih =>
    simp only [closeOver, List.foldr_cons, freeLabels_all]
    change (i ∈ (f.closeOver xs).freeLabels ∧ i ≠ x) ↔ _
    rw [ih, List.mem_cons, not_or]
    tauto

theorem freeLabel_is_label {f : NamedFormula} {i : Nat} (member : i ∈ f.freeLabels) :
    i ∈ f.labels := by
  induction f with
  | imp a b ha hb =>
    rcases List.mem_append.mp member with left | right
    · exact List.mem_append_left _ (ha left)
    · exact List.mem_append_right _ (hb right)
  | all x f ih => exact List.mem_cons_of_mem _ (ih (freeLabels_all.mp member).1)
  | _ => exact member

theorem closed_names (f : NamedFormula) (x : Nat) :
    x ∉ (f.closeOver f.labels).freeLabels := by
  rw [closeOver_freeLabels]
  exact fun h => h.2 (freeLabel_is_label h.1)

theorem relabel_free_congr {names s t : Nat → Nat} {d : Nat} (f : NamedFormula)
    (agree : ∀ i ∈ f.freeLabels, s i = t i) : f.relabel names d s = f.relabel names d t := by
  induction f generalizing d s t with
  | truth | falsity => rfl
  | mem x y | equal x y =>
    simp only [relabel]
    rw [agree x (by simp [freeLabels]), agree y (by simp [freeLabels])]
  | imp a b ha hb =>
    simp only [relabel]
    rw [ha (fun i h => agree i (List.mem_append_left _ h)),
      hb (fun i h => agree i (List.mem_append_right _ h))]
  | all x f ih =>
    simp only [relabel]
    apply congrArg (NamedFormula.all _)
    apply ih
    intro i used
    by_cases bound : i = x
    · simp [put, bound]
    · simp [put, bound, agree i (freeLabels_all.mpr ⟨used,bound⟩)]

private theorem toSet_free_label {n : Nat} (f : NamedFormula) (terms : Nat → SyntacticSemiterm ℒₛₑₜ n)
    {x : Nat} (appears : (f.toSet terms).FVar? x) : ∃ i ∈ f.freeLabels, (terms i).FVar? x := by
  induction f generalizing n terms with
  | truth => simp [toSet] at appears
  | falsity => simp [toSet] at appears
  | mem a b | equal a b =>
    obtain ⟨i, hit⟩ := Semiformula.fvar?_rel.mp appears
    have either : i = 0 ∨ i = 1 := by omega
    rcases either with rfl | rfl
    · exact ⟨a, by simp [freeLabels], hit⟩
    · exact ⟨b, by simp [freeLabels], hit⟩
  | imp a b ha hb =>
    simp only [toSet, Semiformula.imp_eq, Semiformula.fvar?_or, Semiformula.FVar?, Semiformula.freeVariables_not] at appears
    rcases appears with left | right
    · obtain ⟨i, mem, hit⟩ := ha terms left
      exact ⟨i, List.mem_append_left _ mem, hit⟩
    · obtain ⟨i, mem, hit⟩ := hb terms right
      exact ⟨i, List.mem_append_right _ mem, hit⟩
  | all a f ih =>
    simp only [toSet, Semiformula.fvar?_all] at appears
    obtain ⟨i, used, inTerm⟩ := ih (I0_387.Source.SetSyntax.bindTerms terms a) appears
    have differs : i ≠ a := by
      intro same
      simp [I0_387.Source.SetSyntax.bindTerms, same] at inTerm
    refine ⟨i, freeLabels_all.mpr ⟨used,differs⟩, ?_⟩
    simp only [I0_387.Source.SetSyntax.bindTerms, differs, ite_false] at inTerm
    cases ht : terms i with
    | bvar j => simp [ht] at inTerm
    | fvar z => simpa [ht] using inTerm
    | func r a => exact nomatch r

theorem closedFormula_noFree (f : NamedFormula) :
    ((f.closeOver f.labels).toSet (fun i => (Semiterm.fvar i : SyntacticTerm ℒₛₑₜ))).freeVariables = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x used
  obtain ⟨i,found,_⟩ := toSet_free_label (f.closeOver f.labels)
    (fun i => Semiterm.fvar i) used
  exact f.closed_names i found

def closedSentence (f : NamedFormula) : SetTheorySentence :=
  ((f.closeOver f.labels).toSet (fun i => Semiterm.fvar i)).toEmpty f.closedFormula_noFree

theorem closedSentence_emb (f : NamedFormula) :
    (Rewriting.emb f.closedSentence : SetTheoryProposition) =
      (f.closeOver f.labels).toSet (fun i => Semiterm.fvar i) :=
  Semiformula.emb_toEmpty _ _

end NamedFormula
end I0_387Native.NamedTransport
