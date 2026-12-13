module
public import OpenTuring.SetTheory.Graphs.Incidence

/-! Extraction from the incidence presentation after its markers are fixed. -/

@[expose] public section
namespace OpenTuring.SetTheory.Graph.Vertex
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {arity : Nat} {N h : V} {P : V → Prop}
    {R : Vertex V arity → Vertex V arity → Prop}
    (map : OpenTuring.Graph.TotalStrongMultimap (Valid N h P) (Edge h) R)
    (markers : ∀ k ∈ (ω : V), R (.marker k) (.marker k))

include map

theorem marker_closed
    (topImage : R (.anchor (blockBase h)) (.anchor (blockBase h)))
    {k : V} {w : Vertex V arity} (image : R (.marker k) w) :
    ∃ m ∈ (ω : V), w = .marker m := by
  have edge := map.preserves
    (show Edge h (.anchor (blockBase h)) (.marker k) from rfl) topImage image
  have valid := (map.supported image).2
  cases w <;> simp_all [Edge, TopLt, Valid, mem_irrefl]

include map markers

theorem kind_preserved {v w : Vertex V arity} {s : Nat}
    (kindV : kind v = some s) (image : R v w) : kind w = some s := by
  exact map.preserves_sort (markers _ (by simp)) (markers _ (by simp))
    (fun x _ => common_markers h s x) kindV image

theorem point_closed {x : V} {w : Vertex V arity} (image : R (.point x) w) :
    ∃ y ∈ N, w = .point y := by
  have kindW := kind_preserved map markers rfl image
  have valid := (map.supported image).2
  cases w <;> simp_all [kind, Valid]

theorem copy_closed {i : Fin arity} {x : V} {w : Vertex V arity}
    (image : R (.copy i x) w) : ∃ y ∈ N, w = .copy i y := by
  have kindW := kind_preserved map markers rfl image
  have valid := (map.supported image).2
  cases w <;> simp only [kind, Option.some.injEq, Valid] at kindW valid
  case copy j y =>
    have same : j = i := Fin.ext (by omega)
    exact ⟨y, valid, same ▸ rfl⟩
  all_goals simp_all
  omega

theorem tuple_closed {p : V} {w : Vertex V arity} (image : R (.tuple p) w) :
    ∃ q, q ∈ tupleSpace N arity ∧ P q ∧ w = .tuple q := by
  have kindW := kind_preserved map markers rfl image
  have valid := (map.supported image).2
  cases w <;> simp_all [kind, Valid]
  omega

omit markers in
theorem copy_matches {i : Fin arity} {x y z : V}
    (pointImage : R (.point x) (.point y)) (copyImage : R (.copy i x) (.copy i z)) :
    z = y :=
  (map.preserves (show Edge h (.point x) (.copy i x) from rfl) pointImage copyImage).symm

theorem point_unique (i : Fin arity) {x y z : V}
    (first : R (.point x) (.point y)) (second : R (.point x) (.point z)) : y = z := by
  obtain ⟨w, image⟩ := map.total (.copy i x) (map.supported first).1
  obtain ⟨v, _, rfl⟩ := copy_closed map markers image
  exact (copy_matches map first image).symm.trans (copy_matches map second image)

theorem point_injective (i : Fin arity) {x y z : V}
    (first : R (.point x) (.point z)) (second : R (.point y) (.point z)) : x = y := by
  by_contra different
  obtain ⟨v, imageX⟩ := map.total (.copy i x) (map.supported first).1
  obtain ⟨u, _, rfl⟩ := copy_closed map markers imageX
  have sameU := copy_matches map first imageX
  subst u
  obtain ⟨v, imageY⟩ := map.total (.copy i y) (map.supported second).1
  obtain ⟨u, _, rfl⟩ := copy_closed map markers imageY
  have sameU := copy_matches map second imageY
  subst u
  exact edge_loopless h (.copy i z)
    (map.preserves (show Edge h (.copy i x) (.copy i y) from ⟨rfl, different⟩) imageX imageY)

theorem preserves_relation (source target : Fin arity → V)
    (inside : ∀ i, source i ∈ N) (holds : P (tupleCode source))
    (images : ∀ i, R (.point (source i)) (.point (target i))) : P (tupleCode target) := by
  obtain ⟨v, image⟩ := map.total (.tuple (tupleCode source))
    ⟨(tupleCode_mem N source).mpr inside, holds⟩
  obtain ⟨q, inSpace, trueQ, rfl⟩ := tuple_closed map markers image
  have entries (i : Fin arity) : tupleEntry i q = target i := by
    obtain ⟨v, copyImage⟩ := map.total (.copy i (source i)) (inside i)
    obtain ⟨u, _, rfl⟩ := copy_closed map markers copyImage
    have sameU := copy_matches map (images i) copyImage
    subst u
    exact map.preserves (show Edge h (.tuple (tupleCode source)) (.copy i (source i)) from
      tupleEntry_code source i) image copyImage
  obtain ⟨values, _, rfl⟩ := mem_tupleSpace inSpace
  have same : values = target := funext fun i => by simpa using entries i
  simpa only [same] using trueQ

end OpenTuring.SetTheory.Graph.Vertex
