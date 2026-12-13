module
import OpenTuring.SetTheory.Embeddings.ClassGraph

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Embeddings.SetGraph

open OpenTuring.SetTheory.Embeddings

example {V : Type u} {E G : V → V → Prop} {source target : V → Prop}
    (j : ClassGraphEmbedding E E source target G) {a b : V} (edge : G a b) : target b :=
  j.image_mem edge

-- Closed sentences remain observable when the source is empty.
example {V : Type u} [Nonempty V] (E : V → V → Prop) :
    ¬Nonempty (ClassGraphEmbedding E E (fun _ => False) (fun _ => True) (fun _ _ => False)) := by
  rintro ⟨j⟩
  obtain ⟨point⟩ := (inferInstance : Nonempty V)
  let p : OpenTuring.Logic.Membership.Sentence := ⟨.ex (.eq 0 0), Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have preserved := j.elementary p Fin.elim0
  have target : ∃ x : {x : V // True}, x = x := ⟨⟨point, trivial⟩, rfl⟩
  have source : ∃ x : {x : V // False}, x = x := preserved.mpr target
  obtain ⟨x, _⟩ := source
  exact x.property

-- Empty structures still admit elementary identity maps.
example : ClassGraphEmbedding (fun _ _ : Empty => False) (fun _ _ : Empty => False)
    (fun _ => True) (fun _ => True) (fun _ _ => False) where
  map := id
  represents x := nomatch x
  elementary _ _ := Iff.rfl

-- Composition is available across unrelated carrier types and universes.
example {V : Type u} {W : Type v} {X : Type w}
    {E : V → V → Prop} {F : W → W → Prop} {H : X → X → Prop}
    {source : V → Prop} {middle : W → Prop} {target : X → Prop}
    {first : V → W → Prop} {second : W → X → Prop}
    (j : ClassGraphEmbedding E F source middle first)
    (k : ClassGraphEmbedding F H middle target second) :
    ClassGraphEmbedding E H source target (fun x z => ∃ y, first x y ∧ second y z) :=
  k.comp j

example {V : Type u} {W : Type v} {E : V → V → Prop} {F : W → W → Prop}
    {source : V → Prop} {target : W → Prop} {graph : V → W → Prop}
    (j : ClassGraphEmbedding E F source target graph) : Function.Injective j.map :=
  j.injective
