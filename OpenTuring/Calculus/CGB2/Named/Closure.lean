module
public import OpenTuring.Calculus.CGB2.Named.Lowering
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Debruijn
open OpenTuring.ClassicalProof.Named

/-- Universal closure of the first `n` named variables. -/
def closeNames : Nat → FOFormula → FOFormula
  | 0, p => p
  | n + 1, p => .all n (closeNames n p)

theorem closeNames_proof {Ax : FOFormula → Prop} {p : FOFormula}
    (proof : ND Ax [] p) (n : Nat) : ND Ax [] (closeNames n p) := by
  induction n with
  | zero => exact proof
  | succ n ih => exact .allI (by simp) ih

theorem closeNames_hasFree (p : FOFormula) (n x : Nat)
    (absent : x < n ∨ p.hasFree x = false) : (closeNames n p).hasFree x = false := by
  induction n with
  | zero => exact absent.resolve_left (by omega)
  | succ n ih =>
    by_cases same : x = n
    · simp [closeNames, FOFormula.hasFree, same]
    · have inside : x < n ∨ p.hasFree x = false := absent.elim
        (fun h => Or.inl (by omega)) Or.inr
      simp only [closeNames, FOFormula.hasFree, ih inside, Bool.and_false]

theorem closeNames_closed (p : FOFormula) (x : Nat) :
    (closeNames p.freshVar p).hasFree x = false := by
  apply closeNames_hasFree
  by_cases inside : x < p.freshVar
  · exact Or.inl inside
  · exact Or.inr (FOFormula.hasFree_eq_false_of_usesVar
      (p.usesVar_of_ge_freshVar (by omega)))

theorem eval_closeNames {V : Type u} (mem : V → V → Prop) (p : FOFormula)
    (n : Nat) (s : Nat → V) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval mem (closeNames n p) s → OpenTuring.Calculus.CGB2.Named.Semantics.eval mem p s := by
  induction n with
  | zero => exact id
  | succ n ih =>
    intro h
    have unchanged : OpenTuring.Store.set s n (s n) = s := by
      funext i
      by_cases same : i = n <;> simp [OpenTuring.Store.set, same]
    exact ih (by simpa only [unchanged] using h (s n))

/-- A named formula's free-variable bound becomes the de Bruijn bound. -/
theorem lower_bound (p : FOFormula) (σ : Nat → Nat) (n : Nat)
    (bound : ∀ x, p.hasFree x = true → σ x < n) : OpenTuring.Logic.Membership.Bound (lower σ p) n := by
  induction p generalizing σ n with
  | bot => trivial
  | eq x y | mem x y =>
    exact ⟨bound x (by simp [FOFormula.hasFree]), bound y (by simp [FOFormula.hasFree])⟩
  | imp p q ip iq =>
    exact ⟨ip σ n (fun x h => bound x (by simp [FOFormula.hasFree, h])),
      iq σ n (fun x h => bound x (by simp [FOFormula.hasFree, h]))⟩
  | all x p ih =>
    apply ih
    intro y hy
    by_cases same : y = x
    · simp only [same, ite_true]
      omega
    · have below : σ y < n := bound y (by simp [FOFormula.hasFree, natEq_false_of_ne same, hy])
      simp only [same, ite_false]
      omega

theorem lower_closed (p : FOFormula) (closed : ∀ x, p.hasFree x = false) :
    OpenTuring.Logic.Membership.Closed (lower id p) :=
  lower_bound p id 0 (fun x h => by rw [closed x] at h; cases h)

/-- Lowering interprets the same equality and membership, including shadowed
names. It is independent of the proof system. -/
theorem eval_lower {V : Type u} (mem : V → V → Prop) (p : FOFormula)
    (σ : Nat → Nat) (s : Nat → V) :
    OpenTuring.Logic.Membership.eval mem (lower σ p) s ↔ OpenTuring.Calculus.CGB2.Named.Semantics.eval mem p (s ∘ σ) := by
  induction p generalizing σ s with
  | bot | eq | mem => rfl
  | imp p q ip iq => exact imp_congr (ip σ s) (iq σ s)
  | all x p ih =>
    apply forall_congr'
    intro v
    have same : OpenTuring.Logic.Membership.pushValue s v ∘ (fun y => if y = x then 0 else σ y + 1) =
        OpenTuring.Store.set (s ∘ σ) x v := by
      funext y
      by_cases hit : y = x <;> simp [OpenTuring.Logic.Membership.pushValue, OpenTuring.Store.set, hit]
    simpa only [same] using ih (fun y => if y = x then 0 else σ y + 1) (OpenTuring.Logic.Membership.pushValue s v)

/-- Every named theorem has a closed de Bruijn representative. The proof of
the representative and its semantic implication are both constructed. -/
theorem closed_translation {Ax : FOFormula → Prop} {p : FOFormula} (proof : ND Ax [] p) :
    ∃ q, OpenTuring.Logic.Membership.Closed q ∧ ND Ax [] (encode id q) ∧
      ∀ (V : Type u) (mem : V → V → Prop) (s : Nat → V),
        OpenTuring.Logic.Membership.eval mem q s → OpenTuring.Calculus.CGB2.Named.Semantics.eval mem p s := by
  let closed := closeNames p.freshVar p
  let B := namedHeight closed + 1
  let renamed := FOFormula.freshAlpha B closed
  have noFree (x : Nat) : renamed.hasFree x = false := by
    simpa only [renamed, FOFormula.freshAlpha_hasFree] using closeNames_closed p x
  have clean : Clean renamed := clean_renameBinders closed B
  have high : ∀ x < namedHeight renamed, renamed.usesVar x = false := by
    intro x hx
    have hheight : namedHeight renamed = namedHeight closed := namedHeight_renameBinders closed B
    apply FOFormula.freshAlpha_usesVar_false B x closed
    · dsimp [B]
      omega
    · exact closeNames_closed p x
  have alpha : ND Ax [] (.iff closed renamed) := ND.freshAlpha_iff B closed
  have canonicalProof := canonical_equivalent (Ax := Ax) renamed clean high
  refine ⟨lower id renamed, lower_closed renamed noFree, ?_, ?_⟩
  · rw [encode_lower]
    exact .impE (ND.iffEL canonicalProof)
      (.impE (ND.iffEL alpha) (closeNames_proof proof p.freshVar))
  · intro V mem s h
    have interpreted : OpenTuring.Calculus.CGB2.Named.Semantics.eval mem renamed s := (eval_lower mem renamed id s).mp h
    have equivalence : ND (fun _ => False) [] (.iff closed renamed) := ND.freshAlpha_iff B closed
    have meaning := (OpenTuring.Calculus.CGB2.Named.Semantics.eval_iff mem closed renamed s).mp
      (OpenTuring.Calculus.CGB2.Named.Semantics.sound mem (fun _ h => h.elim) equivalence s (by simp))
    exact eval_closeNames mem p p.freshVar s (meaning.mpr interpreted)

end OpenTuring.Calculus.CGB2.Named.Debruijn
