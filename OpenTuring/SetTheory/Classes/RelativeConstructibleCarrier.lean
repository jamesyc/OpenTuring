module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleGraphs
public import OpenTuring.SetTheory.Rank.TaggedPairs
public import OpenTuring.SetTheory.Recursion.FoundationSequences

/-! The successor carrier at a limit rank maps onto its square in its
relative constructible class. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Recursion (functionFromRelation)

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "P" => ConstructiblePoint X

theorem class_taggedPair_val (l r a b : P) :
    (taggedPair l r a b).val = taggedPair l.val r.val a.val b.val := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_taggedPair]
  constructor
  · intro hx
    let p : P := ⟨x,class_mem (taggedPair l r a b).property hx⟩
    rcases mem_taggedPair.mp (show p ∈ taggedPair l r a b from hx) with ⟨y,hy,eq⟩ | ⟨y,hy,eq⟩
    · exact .inl ⟨y.val,hy,(congrArg Subtype.val eq).trans (class_kpair_val l y)⟩
    · exact .inr ⟨y.val,hy,(congrArg Subtype.val eq).trans (class_kpair_val r y)⟩
  · rintro (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
    · let p : P := ⟨y,class_mem a.property hy⟩
      have h : (⟨l,p⟩ₖ : P) ∈ taggedPair l r a b := mem_taggedPair.mpr (.inl ⟨p,hy,rfl⟩)
      exact class_kpair_val l p ▸ h
    · let p : P := ⟨y,class_mem b.property hy⟩
      have h : (⟨r,p⟩ₖ : P) ∈ taggedPair l r a b := mem_taggedPair.mpr (.inr ⟨p,hy,rfl⟩)
      exact class_kpair_val r p ▸ h

/-- The coding and decoding use only the fixed carrier and two tags
from its lower cumulative rank. -/
theorem class_carrier_square (C : P) (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ)
    (naturals : (ω : V) ⊆ cumulativeLevel γ.val) (carrier : C.val = cumulativeLevel γ.succ.val) :
    ∃ g ∈ (C ×ˢ C) ^ C, range g = C ×ˢ C := by
  let z : P := ∅
  let o : P := succ z
  have zVal : z.val = ∅ := TransitiveClass.empty_val
  have oVal : o.val = (1 : V) := (TransitiveClass.succ_val z).trans (congrArg SetTheory.succ zVal)
  have different : z ≠ o := fun eq => SetTheory.zero_ne_one
    (zVal.symm.trans ((congrArg Subtype.val eq).trans oVal))
  let code := taggedPair z o
  have inC (a b : P) (ha : a ∈ C) (hb : b ∈ C) : code a b ∈ C := by
    change (taggedPair z o a b).val ∈ C.val
    rw [class_taggedPair_val,zVal,oVal,carrier]
    exact taggedPair_rank γ closed (naturals _ zero_mem_ω) (naturals _ (ofNat_mem_ω 1))
      (carrier ▸ (show a.val ∈ C.val from ha)) (carrier ▸ (show b.val ∈ C.val from hb))
  have zIn : z ∈ C := by
    change z.val ∈ C.val
    rw [zVal,carrier,OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact empty_subset _
  let decode (p y : P) := ∃ a ∈ C, ∃ b ∈ C, p = code a b ∧ y = (⟨a,b⟩ₖ : P)
  let select (p y : P) := decode p y ∨ ((¬∃ v, decode p v) ∧ y = (⟨z,z⟩ₖ : P))
  let read : SetTheorySemisentence 5 :=
    “C z o p y. ∃ a ∈ C, ∃ b ∈ C, !taggedPairDef p z o a b ∧ !kpair.dfn y a b”
  have readDef : Defined (fun v : Fin 5 → P =>
      ∃ a ∈ v 0, ∃ b ∈ v 0, v 3 = taggedPair (v 1) (v 2) a b ∧ v 4 = ⟨a,b⟩ₖ) read :=
    .mk fun v => by simp [read,taggedPair_defines.iff,kpair.defined.iff]
  have selectDef : ℒₛₑₜ-relation[P] select := by
    refine ⟨“p y. !(Rewriting.emb read) &C &z &o p y ∨
      ((¬∃ w, !(Rewriting.emb read) &C &z &o p w) ∧ y = &((⟨z,z⟩ₖ : P)))”, fun v => ?_⟩
    simp [select,decode,code,readDef.iff,Function.comp_def,Matrix.comp_vecCons',Matrix.vec_single_eq_const]
  have each (p : P) (_ : p ∈ C) : ∃! y, y ∈ C ×ˢ C ∧ select p y := by
    by_cases found : ∃ y, decode p y
    · obtain ⟨_,a,ha,b,hb,codeEq,rfl⟩ := found
      have decoded : decode p (⟨a,b⟩ₖ : P) := ⟨a,ha,b,hb,codeEq,rfl⟩
      refine ⟨_,⟨mem_prod_iff.mpr ⟨a,ha,b,hb,rfl⟩,.inl decoded⟩,fun w h => ?_⟩
      obtain ⟨x,_,y,_,other,rfl⟩ := h.2.resolve_right (fun h => h.1 ⟨_,decoded⟩)
      obtain ⟨rfl,rfl⟩ := taggedPair_injective different (other.symm.trans codeEq)
      rfl
    · exact ⟨_,⟨mem_prod_iff.mpr ⟨z,zIn,z,zIn,rfl⟩,.inr ⟨found,rfl⟩⟩,
        fun w h => (h.2.resolve_left (fun yes => found ⟨w,yes⟩)).2⟩
  obtain ⟨g,fn,entry⟩ := functionFromRelation selectDef each
  refine ⟨g,fn,mem_ext_iff.mpr (fun y => ?_)⟩
  constructor
  · intro hy
    obtain ⟨a,edge⟩ := mem_range_iff.mp hy
    exact (mem_of_mem_functions fn edge).2
  · intro hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hy
    exact mem_range_iff.mpr ⟨code a b,(entry (code a b) _).mpr
      ⟨inC a b ha hb,hy,.inl ⟨a,ha,b,hb,rfl,rfl⟩⟩⟩

end OpenTuring.SetTheory.Classes
