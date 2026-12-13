module
public import I0_387.Source.NativePositions
public import OpenTuring.SetTheory.Classes.TypeBasis
public import OpenTuring.SetTheory.Coding.FormulaWords

@[expose] public section

/-! Native finite types form the actual layer family quantified by the
revised rank sentence. All layers and their family are sets of the model. -/
namespace I0_387Native.NativeGameLayers
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Coding.FormulaWords (Tuple mem_tupleUniverse)
open I0_387.Source NativeTokens NativePositions
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x∈y)

def LayerPredicate (d n p : V) := ∃ s t, TypeTower.Same d n s t ∧ Represents d p s t
instance layerPredicate_defined (d : V) : ℒₛₑₜ-relation[V] (LayerPredicate d) := by
  letI := represents_definable d
  unfold LayerPredicate; definability
noncomputable def layer (d g n : V) : V := sep (arena d g) (LayerPredicate d n) (by definability)
theorem mem_layer (d g n p : V) : p∈layer d g n ↔ p∈arena d g ∧
    ∃ s t, TypeTower.Same d n s t ∧ Represents d p s t := mem_sep_iff

instance layer_defined (d g : V) : ℒₛₑₜ-function₁[V] (layer d g) := by
  have described : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V =>
      ∀ p, p∈v 0 ↔ p∈arena d g ∧ LayerPredicate d (v 1) p) := by definability
  apply described.of_iff
  intro v
  exact ⟨fun eq p => eq ▸ mem_layer d g (v 1) p,
    fun read => mem_ext_iff.mpr (fun p => (read p).trans (mem_layer d g (v 1) p).symm)⟩
noncomputable def family (d g : V) : V := repl (layer d g) (by definability) ω
theorem mem_family (d g u : V) : u∈family d g ↔ ∃ n∈(ω : V), u=layer d g n := repl_spec _

theorem first (d g : V) : atomic E d (family d g) := by
  refine ⟨layer d g 0,(mem_family d g _).mpr ⟨0,zero_mem_ω,rfl⟩,?_⟩
  intro p hp x hx y hy z hz w hw xy zw
  obtain ⟨_,s,t,same,rep⟩ := (mem_layer d g 0 p).mp hp
  have atom := ((TypeTower.same_zero d s t).mp same).2
  obtain ⟨i,hi,xi,yi⟩ := (rep x hx y hy).mp xy
  obtain ⟨j,hj,zj,wj⟩ := (rep z hz w hw).mp zw
  simpa only [xi,yi,zj,wj] using atom i hi j hj

theorem seed_in_layer {d g : V} (trans : IsTransitive d) (f : Point d → Point d)
    (code : ∀ x y, ⟨x.val, y.val⟩ₖ ∈ g ↔ y=f x) (fn : g ∈ d ^ d) (elementary : PreservesSatisfaction d d g)
    {n : V} (hn : n∈(ω : V)) : hull d g⊆layer d g n := by
  intro p hp
  obtain ⟨m,hm,s,t,tuple,_,read,rep⟩ := hull_rep trans f code hp
  exact (mem_layer d g n p).mpr ⟨hull_in_arena d g p hp,s,t,
    TypeBasis.same_of_elementary hn hm tuple read fn elementary,rep⟩

theorem previous {d g : V} (trans : IsTransitive d) (f : Point d → Point d)
    (code : ∀ x y, ⟨x.val, y.val⟩ₖ ∈ g ↔ y=f x) (fn : g ∈ d ^ d) (elementary : PreservesSatisfaction d d g) :
    predecessor E d (hull d g) (family d g) := by
  intro u hu
  obtain ⟨n,hn,rfl⟩ := (mem_family d g u).mp hu
  have nextNat := ω_succ_closed hn
  have twiceNat := ω_succ_closed nextNat
  refine ⟨layer d g (succ (succ n)),(mem_family d g _).mpr ⟨_,twiceNat,rfl⟩,
    seed_in_layer trans f code fn elementary twiceNat,?_⟩
  intro p hp x hx
  obtain ⟨inside,s,t,same,rep⟩ := (mem_layer d g _ p).mp hp
  have valid := same.compatible twiceNat
  obtain ⟨ss,sNat,sRange⟩ := (mem_tupleUniverse d s).mp valid.1
  obtain ⟨tt,_,tRange⟩ := (mem_tupleUniverse d t).mp valid.2.1
  have left : Tuple d s (lh s) := ⟨ss,rfl,sRange⟩
  have right : Tuple d t (lh s) := ⟨tt,valid.2.2.symm,tRange⟩
  obtain ⟨y,hy,one⟩ := ((TypeTower.same_succ d nextNat s t).mp same).2.1 x hx
  obtain ⟨z,hz,two⟩ := ((TypeTower.same_succ d hn (s ⁀' x) (t ⁀' y)).mp one).2.2 x hx
  let a := (s ⁀' x) ⁀' z
  let b := (t ⁀' y) ⁀' x
  have left' : Tuple d a (succ (succ (lh s))) := (left.append hx).append hz
  have right' : Tuple d b (succ (succ (lh s))) := (right.append hy).append hx
  have oldLength := valid.2.2.symm
  have nextLength : lh (t ⁀' y)=lh (s ⁀' x) := by rw [ss.lh_seqCons,tt.lh_seqCons,oldLength]
  have inc (u v : V) : Pairs s t u v → Pairs a b u v := fun h =>
    (pairs_append (ss.seqCons x) (tt.seqCons y) nextLength z x u v).mpr
      (.inl ((pairs_append ss tt oldLength x y u v).mpr (.inl h)))
  obtain ⟨h,atH,sub,repH⟩ := realize_extension trans inside rep left' right' (fun u _ v _ => inc u v)
  refine ⟨h,(mem_layer d g n h).mpr ⟨atH,a,b,two,repH⟩,sub,?_,?_⟩
  · exact ⟨z,hz,(repH z hz x hx).mpr
      ((pairs_append (ss.seqCons x) (tt.seqCons y) nextLength z x z x).mpr (.inr ⟨rfl,rfl⟩))⟩
  · exact ⟨y,hy,(repH x hx y hy).mpr
      ((pairs_append (ss.seqCons x) (tt.seqCons y) nextLength z x x y).mpr
        (.inl ((pairs_append ss tt oldLength x y x y).mpr (.inr ⟨rfl,rfl⟩))))⟩

end I0_387Native.NativeGameLayers
