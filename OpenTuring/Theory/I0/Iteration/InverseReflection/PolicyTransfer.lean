module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Policy

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [TransitiveClass.ContainsOmega P]
variable [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Pt" => Subtype P

/-- Read the refinement requirements in a transitive reserve model.
The action on its internal ranks follows from elementarity there. -/
theorem action_in_reserve {j : Pt → Pt} (elem : Elementary (· ∈ ·) j) {g : V}
    (map : ∀ a : Pt, (j a).val = value g a.val) (w c height s lock κ : Pt)
    (law : FactorAction (value g) w.val c.val height.val s.val lock.val κ.val) :
    FactorAction j w c height s lock κ := by
  obtain ⟨fw,fc,fh,locked,inside,onto,ord,orbit⟩ := law
  have omega := TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P))
  refine ⟨Subtype.ext ((map w).trans fw),Subtype.ext ((map c).trans fc),Subtype.ext ((map height).trans fh),
    fun a ha => Subtype.ext ((map a).trans (locked a.val ha)),fun a ha => ?_,?_,?_,?_⟩
  · change (j a).val ∈ w.val
    rw [map]
    exact inside a.val ha
  · intro b hb
    obtain ⟨a,ha,y⟩ := onto b.val hb
    let p : Pt := ⟨a,TransitiveClass.mem w.property ha⟩
    exact ⟨p,ha,(congrArg (fun v : V => b.val ∈ v) (map p)).mpr y⟩
  · intro t ht
    obtain ⟨jt,le,move,_⟩ := ord t.val ht
    refine ⟨(congrArg (fun v : V => v ∈ height.val) (map t)).mpr jt,(TransitiveClass.subset_iff t (j t)).mpr
      ((congrArg (fun v : V => t.val ⊆ v) (map t)).mpr le),fun small => ?_,
      SetTheoryMap.preservesFunction elem cumulativeLevel_defines ![t]⟩
    exact (congrArg (fun v : V => t.val ∈ v) (map t)).mpr (move ((TransitiveClass.subset_iff κ t).mp small))
  · intro i hi
    have raw : i.val ∈ (ω : V) := omega ▸ (show i.val ∈ (ω : Pt).val from hi)
    apply Subtype.ext
    rw [map,class_znth_val,class_znth_val,TransitiveClass.succ_val]
    exact orbit i.val raw

/-- Extract the entire refinement condition after the smaller root has
been chosen. The enclosing reserve model need have only the ranks through
the ground height. -/
theorem action_from_reserve {d k w c height s lock κ : Pt} (fn : k ∈ d ^ d)
    (law : FactorAction (value k) w c height s lock κ)
    (tr : IsTransitive d.val) (wd : w ∈ d) (cd : c ∈ d) (hd : height ∈ d) (locks : lock.val ⊆ d.val)
    (levels : ∀ t : Pt, t ∈ height → (cumulativeLevel t).val = cumulativeLevel t.val ∧ cumulativeLevel t ∈ d)
    (times : ∀ i ∈ (ω : V), znth s.val i ∈ d.val) :
    FactorAction (value k.val) w.val c.val height.val s.val lock.val κ.val := by
  obtain ⟨fw,fc,fh,locked,inside,onto,ord,orbit⟩ := law
  letI := IsFunction.of_mem ((class_function_iff k d d).mp fn)
  have read (x : Pt) (hx : x ∈ d) : value k.val x.val = (value k x).val :=
    value_of_entry ((class_entry_iff k x _).mp (function_value_entry fn hx))
  have omega := TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P))
  refine ⟨(read w wd).trans (congrArg Subtype.val fw),(read c cd).trans (congrArg Subtype.val fc),
    (read height hd).trans (congrArg Subtype.val fh),?_,?_,?_,?_,?_⟩
  · intro x hx
    let a : Pt := ⟨x,TransitiveClass.mem lock.property hx⟩
    exact (read a (locks _ hx)).trans (congrArg Subtype.val (locked a hx))
  · intro x hx
    let a : Pt := ⟨x,TransitiveClass.mem w.property hx⟩
    exact (congrArg (fun v : V => v ∈ w.val) (read a (tr.transitive w.val wd x hx))).mpr (inside a hx)
  · intro x hx
    let a : Pt := ⟨x,TransitiveClass.mem w.property hx⟩
    obtain ⟨b,hb,mem⟩ := onto a hx
    exact ⟨b.val,hb,(congrArg (fun v : V => x ∈ v) (read b (tr.transitive w.val wd _ hb))).mpr mem⟩
  · intro t ht
    let a : Pt := ⟨t,TransitiveClass.mem height.property ht⟩
    obtain ⟨bIn,le,move,rank⟩ := ord a ht
    have eq := read a (tr.transitive height.val hd t ht)
    refine ⟨(congrArg (fun v : V => v ∈ height.val) eq).mpr bIn,(congrArg (fun v : V => t ⊆ v) eq).mpr
      ((TransitiveClass.subset_iff a (value k a)).mp le),fun small => (congrArg (fun v : V => t ∈ v) eq).mpr
      (move ((TransitiveClass.subset_iff κ a).mpr small)),?_⟩
    have left := levels a ht
    have right := levels (value k a) bIn
    rw [← left.1,read _ left.2,eq,← right.1]
    exact congrArg Subtype.val rank
  · intro i hi
    have raw := (congrArg (fun v : V => i ∈ v) omega).mpr hi
    let a : Pt := ⟨i,TransitiveClass.mem (ω : Pt).property raw⟩
    have inner := congrArg Subtype.val (orbit a raw)
    have dom : znth s a ∈ d := by
      change (znth s a).val ∈ d.val
      rw [class_znth_val]; exact times i hi
    rw [← read _ dom,class_znth_val,class_znth_val,TransitiveClass.succ_val] at inner
    exact inner

end OpenTuring.Theory.I0.Iteration.InverseReflection
