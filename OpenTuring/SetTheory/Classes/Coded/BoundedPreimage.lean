module
public import OpenTuring.SetTheory.Classes.Coded.Sequences
public import OpenTuring.SetTheory.Coding.GraphPreimage

public section

open OpenTuring.SetTheory.Classes (class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem class_preimage_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (W g A : ConstructiblePoint X) : (boundedPreimage W g A).val = boundedPreimage W.val g.val A.val := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_boundedPreimage_at]
  constructor
  · intro inside
    let p : ConstructiblePoint X := ⟨t, class_mem (boundedPreimage W g A).property inside⟩
    have prior : p ∈ boundedPreimage W g A := inside
    obtain ⟨inW, y, hy, edge⟩ := mem_boundedPreimage_at.mp prior
    exact ⟨inW, y.val, hy, (class_at_iff g p y).mp edge⟩
  · rintro ⟨inW, y, inA, edge⟩
    let p : ConstructiblePoint X := ⟨t, class_mem W.property inW⟩
    let out : ConstructiblePoint X := ⟨y, class_mem A.property inA⟩
    have found : p ∈ boundedPreimage W g A := mem_boundedPreimage_at.mpr
      ⟨inW, out, inA, (class_at_iff g p out).mpr edge⟩
    exact found

end OpenTuring.SetTheory
