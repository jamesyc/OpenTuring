module
public import OpenTuring.Store

/-! Computable placement of logical store locations into a caller's register
domain. The partial inverse makes allocation executable without choosing an
inverse, and preserves every location outside the image. -/

@[expose] public section
namespace OpenTuring.Store
universe u v w

/-- An injective placement with a computable partial inverse. -/
structure Placement (Role : Type u) (Reg : Type v) where
  encode : Role → Reg
  decode : Reg → Option Role
  decode_encode (role : Role) : decode (encode role) = some role
  encode_decode {reg : Reg} {role : Role} : decode reg = some role → encode role = reg

namespace Placement
variable {Role : Type u} {Reg : Type v} {Value : Type w}

theorem injective (p : Placement Role Reg) : Function.Injective p.encode := by
  intro a b same
  have := congrArg p.decode same
  simpa only [p.decode_encode, Option.some.injEq] using this

/-- Assemble logical values over a caller-provided frame. -/
def assemble (p : Placement Role Reg) (values : Store Value Role)
    (frame : Store Value Reg) : Store Value Reg :=
  fun reg => match p.decode reg with
    | some role => values role
    | none => frame reg

@[simp] theorem assemble_encode (p : Placement Role Reg) (values : Store Value Role)
    (frame : Store Value Reg) (role : Role) :
    p.assemble values frame (p.encode role) = values role := by
  simp only [assemble, p.decode_encode]

theorem assemble_unassigned (p : Placement Role Reg) (values : Store Value Role)
    (frame : Store Value Reg) {reg : Reg} (unassigned : p.decode reg = none) :
    p.assemble values frame reg = frame reg := by
  simp only [assemble, unassigned]

@[simp] theorem project_assemble (p : Placement Role Reg) (values : Store Value Role)
    (frame : Store Value Reg) : Store.project p.encode (p.assemble values frame) = values := by
  funext role
  exact p.assemble_encode values frame role

/-- Updating an allocated location changes only the corresponding logical value. -/
theorem assemble_set [DecidableEq Role] [DecidableEq Reg] (p : Placement Role Reg)
    (values : Store Value Role) (frame : Store Value Reg) (role : Role) (value : Value) :
    (p.assemble values frame).set (p.encode role) value =
      p.assemble (values.set role value) frame := by
  funext reg
  cases decoded : p.decode reg with
  | none =>
    have different : reg ≠ p.encode role := by
      intro same
      subst reg
      rw [p.decode_encode] at decoded
      contradiction
    simp only [set, different, ↓reduceIte, assemble, decoded]
  | some found =>
    have same : reg = p.encode role ↔ found = role := by
      rw [← p.encode_decode decoded]
      exact ⟨fun same => p.injective same, congrArg p.encode⟩
    simp only [set, same, assemble, decoded]

/-- An update outside the placement changes only the frame. -/
theorem assemble_set_unassigned [DecidableEq Reg] (p : Placement Role Reg)
    (values : Store Value Role) (frame : Store Value Reg) {reg : Reg}
    (unassigned : p.decode reg = none) (value : Value) :
    (p.assemble values frame).set reg value = p.assemble values (frame.set reg value) := by
  funext other
  by_cases same : other = reg
  · subst other
    simp only [set, ↓reduceIte, assemble, unassigned]
  · cases decoded : p.decode other <;> simp only [set, same, ↓reduceIte, assemble, decoded]

/-- A complete placement has no physical locations outside its image. -/
def Covers (p : Placement Role Reg) : Prop := ∀ reg, (p.decode reg).isSome

/-- The inverse of a complete placement, computed from its decoder. -/
def inverse (p : Placement Role Reg) (covers : p.Covers) (reg : Reg) : Role :=
  (p.decode reg).get (covers reg)

@[simp] theorem inverse_encode (p : Placement Role Reg) (covers : p.Covers) (role : Role) :
    p.inverse covers (p.encode role) = role := by
  simp only [inverse, p.decode_encode, Option.get_some]

@[simp] theorem encode_inverse (p : Placement Role Reg) (covers : p.Covers) (reg : Reg) :
    p.encode (p.inverse covers reg) = reg := by
  apply p.encode_decode
  exact (Option.some_get (covers reg)).symm

/-- Assemble a complete placement without an arbitrary default value. -/
def assembleTotal (p : Placement Role Reg) (covers : p.Covers)
    (values : Store Value Role) : Store Value Reg := Store.project (p.inverse covers) values

@[simp] theorem assembleTotal_encode (p : Placement Role Reg) (covers : p.Covers)
    (values : Store Value Role) (role : Role) :
    p.assembleTotal covers values (p.encode role) = values role := by
  simp only [assembleTotal, project, Function.comp_apply, p.inverse_encode]

/-- The same store update law applies to a complete placement. -/
theorem assembleTotal_set [DecidableEq Role] [DecidableEq Reg] (p : Placement Role Reg)
    (covers : p.Covers) (values : Store Value Role) (role : Role) (value : Value) :
    (p.assembleTotal covers values).set (p.encode role) value =
      p.assembleTotal covers (values.set role value) := by
  apply Eq.symm
  apply set_comp
  intro reg
  constructor
  · intro same
    rw [← same, p.encode_inverse]
  · intro same
    subst reg
    exact p.inverse_encode covers role

end Placement
end OpenTuring.Store
