module
public import OpenTuring.SetTheory.Classes.FiniteGame

@[expose] public section

/-! Compress two free variables into a single definable pair code. Iterating
the same syntax transformation handles every finite arity. -/
namespace OpenTuring.SetTheory.Classes.FiniteGame

def Formula.rename : {n m : Nat} → Formula n → (Fin n → Fin m) → Formula m
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .bot, _ => .bot
  | _, _, .imp p q, f => .imp (p.rename f) (q.rename f)
  | _, _, .ex p, f => .ex (p.rename (Fin.cases 0 (Fin.succ ∘ f)))

theorem Formula.rename_eval {A : Type u} (E : Relation A) {n m} (φ : Formula n)
    (f : Fin n → Fin m) (v : Fin m → A) :
    (φ.rename f).eval E v ↔ φ.eval E (v ∘ f) := by
  induction φ generalizing m with
  | mem | bot => rfl
  | imp a b ai bi => simp only [rename, eval, ai, bi]
  | ex p ih =>
    simp only [rename, eval]
    apply exists_congr
    intro x
    have h : Fin.cases x v ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x (v ∘ f) := by
      funext i
      cases i using Fin.cases <;> rfl
    simpa only [h] using ih (Fin.cases 0 (Fin.succ ∘ f)) (Fin.cases x v)

def andF {n} (p q : Formula n) : Formula n := .imp (.imp p (.imp q .bot)) .bot

theorem and_eval {A n} (E : Relation A) (p q : Formula n) (v : Fin n → A) :
    (andF p q).eval E v ↔ p.eval E v ∧ q.eval E v := by
  classical
  simp [andF, Formula.eval]

/-- The object-language projections each have only two free variables. -/
structure PairCoding {A : Type u} (E : Relation A) where
  pair : A → A → A
  injective : ∀ {x y a b}, pair x y = pair a b → x = a ∧ y = b
  left : Formula 2
  right : Formula 2
  graphs : ∀ c x y, (left.eval E (two c x) ∧ right.eval E (two c y)) ↔ c = pair x y

variable {A : Type u} {E : Relation A}

def skipCode {n} : Fin (n+2) → Fin (n+3) :=
  Fin.cases 0 (Fin.cases 1 fun i => i.succ.succ.succ)

/-- Under the two new binders the environment is x, y, code, rest. -/
def PairCoding.merge (C : PairCoding E) {n} (φ : Formula (n+2)) : Formula (n+1) :=
  .ex (.ex (andF (andF (C.left.rename (two 2 0)) (C.right.rename (two 2 1)))
    (φ.rename skipCode)))

private theorem pair_env {A : Type u} {B : Type v} (f : A → B) (x y : A) :
    f ∘ two x y = two (f x) (f y) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem PairCoding.merge_eval (C : PairCoding E) {n} (φ : Formula (n+2))
    (x y : A) (v : Fin n → A) :
    (C.merge φ).eval E (Fin.cases (C.pair x y) v) ↔
      φ.eval E (Fin.cases x (Fin.cases y v)) := by
  let stack (a b : A) : Fin (n+3) → A := Fin.cases a (Fin.cases b (Fin.cases (C.pair x y) v))
  have skip (a b) : stack a b ∘ skipCode = Fin.cases a (Fin.cases b v) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  change (∃ b a, (andF (andF _ _) _).eval E (stack a b)) ↔ _
  simp only [and_eval, Formula.rename_eval, pair_env, skip]
  constructor
  · rintro ⟨b, a, proj, h⟩
    obtain ⟨rfl, rfl⟩ := C.injective ((C.graphs _ a b).mp proj)
    exact h
  · intro h
    exact ⟨y, x, (C.graphs _ _ _).mpr rfl, h⟩

def BinaryAgreement (E : Relation A) (j : A → A) :=
  ∀ (p : Formula 2) (x y : A), p.eval E (two x y) ↔ p.eval E (two (j x) (j y))

theorem PairCoding.map_pair (C : PairCoding E) {j : A → A} (h : BinaryAgreement E j) (x y) :
    j (C.pair x y) = C.pair (j x) (j y) := by
  obtain ⟨l, r⟩ := (C.graphs _ x y).mpr rfl
  exact (C.graphs _ _ _).mp ⟨(h C.left _ x).mp l, (h C.right _ y).mp r⟩

theorem PairCoding.elementary (C : PairCoding E) {j : A → A} (h : BinaryAgreement E j) :
    ∀ {n} (φ : Formula n) (v : Fin n → A), φ.eval E v ↔ φ.eval E (j ∘ v) := by
  intro n
  induction n with
  | zero =>
    intro φ v
    have e : j ∘ v = v := funext fun i => Fin.elim0 i
    rw [e]
  | succ n ih =>
    intro φ v
    cases n with
    | zero =>
      have env (w : Fin 1 → A) : two (w 0) (w 0) ∘ (fun _ : Fin 1 => (0 : Fin 2)) = w := by
        funext i
        obtain rfl := Subsingleton.elim i 0
        rfl
      let f := fun _ : Fin 1 => (0 : Fin 2)
      have e := h (φ.rename f) (v 0) (v 0)
      rw [Formula.rename_eval, Formula.rename_eval, env v] at e
      exact e.trans (Iff.of_eq (congrArg (φ.eval E) (env (j ∘ v))))
    | succ n =>
      let tail (i : Fin n) := v i.succ.succ
      let u : Fin (n+1) → A := Fin.cases (C.pair (v 0) (v 1)) tail
      have e := ih (C.merge φ) u
      have u' : j ∘ u = Fin.cases (C.pair (j (v 0)) (j (v 1))) (j ∘ tail) := by
        funext i
        cases i using Fin.cases with
        | zero => exact C.map_pair h _ _
        | succ => rfl
      have split (w : Fin (n+2) → A) :
          Fin.cases (w 0) (Fin.cases (w 1) (fun i : Fin n => w i.succ.succ)) = w := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> rfl
      rw [u'] at e
      simp only [u, C.merge_eval, tail, split v] at e
      exact e.trans (Iff.of_eq (congrArg (φ.eval E) (split (j ∘ v))))

/-- Totality and equality reflection identify a single embedding before any
tuple coding is available. -/
theorem Covered.embedding {P : Type w} {pairs : P → Relation A} {L : Layers E pairs}
    {g : Relation A} (cover : Covered L g) (ext : Extensional E)
    (total : ∀ x, ∃ y, g x y) :
    ∃ j : A → A, (∀ x y, g x y ↔ y = j x) ∧
      (∀ ⦃x y⦄, j x = j y → x = y) ∧ BinaryAgreement E j := by
  let j x := Classical.choose (total x)
  have mem (x) : g x (j x) := Classical.choose_spec (total x)
  refine ⟨j, ?_, fun {x y} => (cover.equality ext (mem x) (mem y)).mpr, ?_⟩
  · intro x y
    exact ⟨fun xy => (cover.equality ext xy (mem x)).mp rfl, fun eq => eq ▸ mem x⟩
  · exact fun φ x y => cover.binary (mem x) (mem y) φ

/-- The graph obtained from directed tokens and totality is an elementary
self-embedding whenever the domain admits definable pair codes. -/
theorem Covered.elementary {P : Type w} {pairs : P → Relation A} {L : Layers E pairs}
    {g : Relation A} (cover : Covered L g) (ext : Extensional E)
    (total : ∀ x, ∃ y, g x y) (C : PairCoding E) :
    ∃ j : A → A, (∀ x y, g x y ↔ y = j x) ∧
      (∀ ⦃x y⦄, j x = j y → x = y) ∧
      (∀ {n} (φ : Formula n) (v : Fin n → A), φ.eval E v ↔ φ.eval E (j ∘ v)) := by
  obtain ⟨j, graph, inj, binary⟩ := cover.embedding ext total
  exact ⟨j, graph, inj, C.elementary binary⟩

end OpenTuring.SetTheory.Classes.FiniteGame
