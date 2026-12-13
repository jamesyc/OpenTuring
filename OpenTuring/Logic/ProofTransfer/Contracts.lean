module

/-! Semantic and derivation contracts for an ordinary translation. -/
@[expose] public section

namespace OpenTuring.Logic.ProofTransfer

variable {F : Type u} {G : Type v}

def SemanticPreservation (translate : F → G) (source : F → Prop) (target : G → Prop) : Prop :=
  ∀ p, target (translate p) ↔ source p

def DerivationPreservation (translate : F → G) (source : F → Prop) (target : G → Prop) : Prop :=
  ∀ p, source p → target (translate p)

variable {H : Type w}

theorem SemanticPreservation.identity (P : F → Prop) : SemanticPreservation id P P :=
  fun _ => Iff.rfl

theorem SemanticPreservation.comp {first : F → G} {second : G → H}
    {P : F → Prop} {Q : G → Prop} {R : H → Prop}
    (a : SemanticPreservation first P Q) (b : SemanticPreservation second Q R) :
    SemanticPreservation (second ∘ first) P R :=
  fun p => (b (first p)).trans (a p)

theorem DerivationPreservation.identity (P : F → Prop) : DerivationPreservation id P P :=
  fun _ h => h

theorem DerivationPreservation.comp {first : F → G} {second : G → H}
    {P : F → Prop} {Q : G → Prop} {R : H → Prop}
    (a : DerivationPreservation first P Q) (b : DerivationPreservation second Q R) :
    DerivationPreservation (second ∘ first) P R :=
  fun p hp => b (first p) (a p hp)

end OpenTuring.Logic.ProofTransfer
