module
public import OpenTuring.SetTheory.Classes.EndEmbeddingTuples

/-! Membership end embeddings preserve formula records and well-formed words. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.MembershipEndEmbedding

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

theorem map_sUnion (a : V) : f (⋃ˢ a) = ⋃ˢ f a := by
  apply mem_ext_iff.mpr
  intro z
  rw [j.mem_image_iff,mem_sUnion_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨b,hb,mem⟩ := mem_sUnion_iff.mp hx
    exact ⟨f b,(j.mem_iff _ _).mpr hb,(j.mem_iff _ _).mpr mem⟩
  · rintro ⟨b,hb,hz⟩
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff b a).mp hb
    obtain ⟨y,hy,rfl⟩ := (j.mem_image_iff z x).mp hz
    exact ⟨y,mem_sUnion_iff.mpr ⟨x,hx,hy⟩,rfl⟩

theorem map_sInter (a : V) : f (⋂ˢ a) = ⋂ˢ f a := by
  apply mem_ext_iff.mpr
  intro z
  rw [j.mem_image_iff,mem_sInter_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨pop,each⟩ := mem_sInter_iff.mp hx
    obtain ⟨b,hb⟩ := pop.nonempty
    refine ⟨⟨f b,(j.mem_iff _ _).mpr hb⟩,fun y hy => ?_⟩
    obtain ⟨c,hc,rfl⟩ := (j.mem_image_iff y a).mp hy
    exact (j.mem_iff x c).mpr (each c hc)
  · rintro ⟨pop,each⟩
    obtain ⟨b,hb⟩ := pop.nonempty
    obtain ⟨c,hc,rfl⟩ := (j.mem_image_iff b a).mp hb
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff z c).mp (each _ hb)
    refine ⟨x,mem_sInter_iff.mpr ⟨⟨c,hc⟩,fun d hd => ?_⟩,rfl⟩
    exact (j.mem_iff x d).mp (each _ ((j.mem_iff _ _).mpr hd))

theorem map_sep (a : V) {P : V → Prop} {R : W → Prop} (pDef : ℒₛₑₜ-predicate[V] P)
    (rDef : ℒₛₑₜ-predicate[W] R) (agrees : ∀ x ∈ a, P x ↔ R (f x)) :
    f (sep a P pDef) = sep (f a) R rDef := by
  apply mem_ext_iff.mpr
  intro z
  rw [j.mem_image_iff,mem_sep_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,h⟩ := mem_sep_iff.mp hx
    exact ⟨(j.mem_iff _ _).mpr mem,(agrees _ mem).mp h⟩
  · rintro ⟨mem,h⟩
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff z a).mp mem
    exact ⟨x,mem_sep_iff.mpr ⟨hx,(agrees _ hx).mpr h⟩,rfl⟩

theorem map_pi1 (a : V) : f (kpair.π₁ a) = kpair.π₁ (f a) := by simp only [kpair.π₁,j.map_sUnion,j.map_sInter]

theorem map_pi2 (a : V) : f (kpair.π₂ a) = kpair.π₂ (f a) := by
  unfold kpair.π₂
  rw [j.map_sUnion]
  congr 1
  let P (x : V) := x ∈ ⋂ˢ a → ⋃ˢ a = ⋂ˢ a
  let R (x : W) := x ∈ ⋂ˢ f a → ⋃ˢ f a = ⋂ˢ f a
  have pDef : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have rDef : ℒₛₑₜ-predicate[W] R := by unfold R; definability
  have eq := j.map_sep (⋃ˢ a) pDef rDef (fun x _ => by
    simp only [P,R,← j.map_sInter,← j.map_sUnion,j.mem_iff,j.toEmbedding.injective.eq_iff])
  simpa only [j.map_sUnion] using eq

theorem map_znth {s : V} (hs : Seq s) (i : V) : f (znth s i) = znth (f s) (f i) := by
  by_cases hi : i ∈ lh s
  · exact ((j.map_seq s hs).znth_eq_of_mem ((j.edge_iff s _ _).mpr (hs.znth hi))).symm
  · have outside : f i ∉ lh (f s) := by rw [← j.map_length s hs,j.mem_iff]; exact hi
    rw [znth_prop_not (.inr hi),znth_prop_not (.inr outside)]
    exact j.map_empty

theorem map_numeral (n : Nat) : f (SetTheory.ofNat n) = SetTheory.ofNat n := by
  induction n with
  | zero => exact j.map_empty
  | succ n ih => exact (j.map_succ (SetTheory.ofNat n)).trans (congrArg SetTheory.succ ih)

theorem map_arity {word : V} (s : Seq word) (i : V) : f (nodeArity word i) = nodeArity (f word) (f i) := by
  simp only [nodeArity,j.map_pi1,j.map_znth s]

theorem map_kind {word : V} (s : Seq word) (i : V) : f (nodeKind word i) = nodeKind (f word) (f i) := by
  simp only [nodeKind,j.map_pi1,j.map_pi2,j.map_znth s]

theorem map_first {word : V} (s : Seq word) (i : V) : f (firstOperand word i) = firstOperand (f word) (f i) := by
  simp only [firstOperand,j.map_pi1,j.map_pi2,j.map_znth s]

theorem map_second {word : V} (s : Seq word) (i : V) : f (secondOperand word i) = secondOperand (f word) (f i) := by
  simp only [secondOperand,j.map_pi2,j.map_znth s]

theorem map_node_iff {word : V} (s : Seq word) (i : V) :
    IsFormulaNode (f word) (f i) ↔ IsFormulaNode word i := by
  have tag (n : Nat) : f (nodeKind word i) = SetTheory.ofNat n ↔ nodeKind word i = SetTheory.ofNat n := by
    rw [← j.map_numeral n,j.toEmbedding.injective.eq_iff]
  have tag0 : f (nodeKind word i) = (0 : W) ↔ nodeKind word i = (0 : V) := tag 0
  have tag1 : f (nodeKind word i) = (1 : W) ↔ nodeKind word i = (1 : V) := tag 1
  have tag2 : f (nodeKind word i) = (2 : W) ↔ nodeKind word i = (2 : V) := tag 2
  have tag3 : f (nodeKind word i) = (3 : W) ↔ nodeKind word i = (3 : V) := tag 3
  have tag4 : f (nodeKind word i) = (4 : W) ↔ nodeKind word i = (4 : V) := tag 4
  have tag5 : f (nodeKind word i) = (5 : W) ↔ nodeKind word i = (5 : V) := tag 5
  simp only [IsFormulaNode,← j.map_kind s,← j.map_first s,← j.map_second s,← j.map_arity s,
    ← j.map_succ,← j.map_omega,j.mem_iff,j.toEmbedding.injective.eq_iff,tag0,tag1,tag2,tag3,tag4,tag5]

theorem map_word_iff {word : V} (s : Seq word) : IsFormulaWord (f word) ↔ IsFormulaWord word := by
  simp only [IsFormulaWord, j.map_seq word s, s, true_and, ← j.map_length word s, ← j.map_omega, j.mem_iff]
  apply and_congr_right
  intro _
  constructor
  · exact fun each i hi => (j.map_node_iff s i).mp (each _ ((j.mem_iff _ _).mpr hi))
  · intro each i hi
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff i (lh word)).mp hi
    exact (j.map_node_iff s x).mpr (each x hx)

end OpenTuring.SetTheory.MembershipEndEmbedding
