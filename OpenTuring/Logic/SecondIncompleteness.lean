module

/-! The implicational argument for second incompleteness. The carrier may
be a type of closed sentences. Identification of the box with an actual
proof predicate belongs to the instance. -/
@[expose] public section

namespace OpenTuring.Logic

structure ImplicationalDeduction (F : Type u) where
  proves : F → Prop
  falsum : F
  imp : F → F → F
  apply_imp {p q} : proves (imp p q) → proves p → proves q
  compose {p q r} : proves (imp p q) → proves (imp q r) → proves (imp p r)
  apply_under {p q r} : proves (imp p (imp q r)) → proves (imp p q) → proves (imp p r)

structure DerivabilityData {F : Type u} (D : ImplicationalDeduction F) where
  box : F → F
  necessitate {p} : D.proves p → D.proves (box p)
  distribute (p q) : D.proves (D.imp (box (D.imp p q)) (D.imp (box p) (box q)))
  iterate (p) : D.proves (D.imp (box p) (box (box p)))
  diagonal : ∃ g, D.proves (D.imp g (D.imp (box g) D.falsum)) ∧
    D.proves (D.imp (D.imp (box g) D.falsum) g)

theorem DerivabilityData.no_proof_of_internal_consistency {F : Type u} {D : ImplicationalDeduction F}
    (B : DerivabilityData D) (consistent : ¬D.proves D.falsum) :
    ¬D.proves (D.imp (B.box D.falsum) D.falsum) := by
  intro hcon
  obtain ⟨g, hg, back⟩ := B.diagonal
  have first := D.apply_imp (B.distribute _ _) (B.necessitate hg)
  have second := D.compose first (B.distribute (B.box g) D.falsum)
  have noG := D.compose (D.apply_under second (B.iterate g)) hcon
  exact consistent (D.apply_imp noG (B.necessitate (D.apply_imp back noG)))

/-- Consequences of a boxed contradiction inherit negative unprovability. -/
theorem DerivabilityData.no_negative_of_refutation_implications
    {F : Type u} {D : ImplicationalDeduction F} {R P : F}
    (B : DerivabilityData D) (consistent : ¬ D.proves D.falsum)
    (boxed : D.proves (D.imp (B.box D.falsum) R))
    (consequence : D.proves (D.imp R P)) : ¬ D.proves (D.imp P D.falsum) :=
  fun negative => B.no_proof_of_internal_consistency consistent
    (D.compose boxed (D.compose consequence negative))

end OpenTuring.Logic
