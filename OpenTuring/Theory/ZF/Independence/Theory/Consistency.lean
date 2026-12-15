module
public import OpenTuring.Theory.ZF.Independence.Theory.CheckerConsistency
public import OpenTuring.Theory.ZF.Independence.Interpretation.SetLanguageSoundness

/-! Full set-language soundness of the checker. The companion consistency
proof in `CheckerConsistency` needs only the falsity instance, not this
translation theorem for arbitrary sentences. -/
@[expose] public section
namespace OpenTuring.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Internal.Tait (chiS)

lemma eval_verumsS {L : Language} {M : Type*} [Tarski.Structure L M] (b : Fin 0 → M) (f : Empty → M) :
    ∀ n, (verumsS n : Sentence L).Eval b f
  | 0 => by simp [verumsS]
  | n + 1 => by simpa [verumsS] using eval_verumsS b f n

theorem true_of_cprov {θ : Sentence ℒₛₑₜ} (h : CProv (chiS 0 (⌜θ⌝ : ℕ))) {V : Type}
    [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : V↓[ℒₛₑₜ] ⊧ θ := by
  have hx := exact_true (exactProvable_of_cprov h) (V := V) (fun _ => ∅)
  rw [chiS_quote] at hx
  have := (ev_trX (V := V) (Rewriting.emb θ : Semiproposition ℒₛₑₜ 0) 0 0 (fun _ => ∅) rfl
    (fun i => i.elim0)).1.mp hx
  simpa [models_iff, Semiformula.eval_emb, Matrix.empty_eq] using this

end OpenTuring.Halting
