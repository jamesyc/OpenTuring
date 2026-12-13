module

public import OpenTuring.Arithmetic.Interpretation.Templates

@[expose] public section

namespace OpenTuring.Arithmetic.Interpretation

open FFL FFL.FirstOrder

variable {Target : Language} (ι : Interp Target)

/-- A template instance. -/
def tpl {k n : ℕ} (φ : Semisentence Target k) (w : Fin k → Semiterm Target ℕ n) :
    Semiformula Target ℕ n :=
  (Rewriting.emb φ : Semiproposition Target k) ⇜ w

/-- `[#k, #(j + d)]`: the value variable at `k`, the term variables pushed up by `d`. -/
def pushV {n : ℕ} (d : ℕ) (k : Fin (n + d)) : Fin (n + 1) → Semiterm Target ℕ (n + d) :=
  Fin.cases #k fun j => #(j.addNat d)

/-- The graph of a standard term: the value is `#0`, the term's variables are `#(i+1)`. -/
def Gx {n : ℕ} (ε : Semiterm Target ℕ n) : Semiterm ℒₒᵣ ℕ n → Semiformula Target ℕ (n + 1)
  | #z => tpl ι.eq ![Rew.bShift ε, #0, #z.succ]
  | &x => tpl ι.eq ![Rew.bShift ε, #0, &x]
  | .func Language.ORing.Func.zero _ => tpl ι.zero ![Rew.bShift ε, #0]
  | .func Language.ORing.Func.one _ => tpl ι.one ![Rew.bShift ε, #0]
  | .func Language.ORing.Func.add v =>
    ∃¹ ∃¹ (((Gx ε (v 0)) ⇜ pushV 3 1 ⋏ (Gx ε (v 1)) ⇜ pushV 3 0) ⋏
      tpl ι.add ![Rew.bShift (Rew.bShift (Rew.bShift ε)), #1, #0, #2])
  | .func Language.ORing.Func.mul v =>
    ∃¹ ∃¹ (((Gx ε (v 0)) ⇜ pushV 3 1 ⋏ (Gx ε (v 1)) ⇜ pushV 3 0) ⋏
      tpl ι.mul ![Rew.bShift (Rew.bShift (Rew.bShift ε)), #1, #0, #2])

/-- The template of an ℒₒᵣ relation. -/
def relTx {k : ℕ} : Language.ORing.Rel k → Semisentence Target 3
  | .eq => ι.eq
  | .lt => ι.lt

/-- The translation of an atom. -/
def atomJx {n k : ℕ} (ε : Semiterm Target ℕ n) (r : Language.ORing.Rel k)
    (t₀ t₁ : Semiterm ℒₒᵣ ℕ n) : Semiformula Target ℕ n :=
  ∃¹ ∃¹ (((Gx ι ε t₀) ⇜ pushV 2 1 ⋏ (Gx ι ε t₁) ⇜ pushV 2 0) ⋏
    tpl (relTx ι r) ![Rew.bShift (Rew.bShift ε), #1, #0])

/-- The marker translation of a standard formula. -/
def Jx : {n : ℕ} → Semiterm Target ℕ n → Semiformula ℒₒᵣ ℕ n → Semiformula Target ℕ n
  | _, _, .verum => ⊤
  | _, _, .falsum => ⊥
  | _, ε, .rel (arity := 2) r v => atomJx ι ε r (v 0) (v 1)
  | _, ε, .nrel (arity := 2) r v => ∼atomJx ι ε r (v 0) (v 1)
  | _, ε, .and p q => Jx ε p ⋏ Jx ε q
  | _, ε, .or p q => Jx ε p ⋎ Jx ε q
  | _, ε, .all p => ∀¹ (∼tpl ι.dom ![Rew.bShift ε, #0] ⋎ Jx (Rew.bShift ε) p)
  | _, ε, .exs p => ∃¹ (tpl ι.dom ![Rew.bShift ε, #0] ⋏ Jx (Rew.bShift ε) p)

end OpenTuring.Arithmetic.Interpretation
