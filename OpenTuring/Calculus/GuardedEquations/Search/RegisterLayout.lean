module
public import OpenTuring.Compiler.Program
@[expose] public section
namespace OpenTuring.Equational.SearchProgram
open OpenTuring.Compiler

/-- Logical roles used by the guarded-equation search algorithm. No physical
register indices or register-file cardinality are part of these roles. -/
inductive RegisterRole
  | trialIndex | payload | goal | incumbent | guess | contextWord | dictionary
  | auxiliary | scratch | token | expected
  deriving DecidableEq, Repr

/-- A client supplies distinct registers for the algorithm's logical roles.
Other registers form an unrestricted frame; no spare register is required. -/
class RegisterLayout (Reg : outParam Type) where
  register : RegisterRole → Reg
  injective : ∀ {a b}, register a = register b → a = b

variable {Reg : Type} [RegisterLayout Reg]

@[simp] theorem RegisterLayout.register_eq_iff (a b : RegisterRole) :
    (register a : Reg) = register b ↔ a = b :=
  ⟨RegisterLayout.injective, congrArg RegisterLayout.register⟩

@[simp] abbrev np : Reg := RegisterLayout.register .trialIndex
@[simp] abbrev pl : Reg := RegisterLayout.register .payload
@[simp] abbrev goal : Reg := RegisterLayout.register .goal
@[simp] abbrev fr : Reg := RegisterLayout.register .incumbent
@[simp] abbrev gues : Reg := RegisterLayout.register .guess
@[simp] abbrev lv : Reg := RegisterLayout.register .contextWord
@[simp] abbrev dc : Reg := RegisterLayout.register .dictionary
@[simp] abbrev u : Reg := RegisterLayout.register .auxiliary
@[simp] abbrev tmp : Reg := RegisterLayout.register .scratch
@[simp] abbrev tok : Reg := RegisterLayout.register .token
@[simp] abbrev expected : Reg := RegisterLayout.register .expected

/-- A register outside the role assignment. -/
def Unassigned (r : Reg) : Prop := ∀ role, r ≠ RegisterLayout.register role

@[simp] theorem Unassigned.ne_role {r : Reg} (outside : Unassigned r) (role : RegisterRole) :
    r ≠ RegisterLayout.register role := outside role

/-- The frame invariant used when comparing a completed search with a reset store. -/
def ClearedFrame {V : Type} [OfNat V 0] (s : Store V Reg) : Prop :=
  ∀ r, Unassigned r → s r = 0

theorem store_ext_roles {V : Type} (s t : Store V Reg)
    (roles : ∀ role, s (RegisterLayout.register role) = t (RegisterLayout.register role))
    (frame : ∀ r, Unassigned r → s r = t r) : s = t := by
  classical
  funext r
  by_cases assigned : ∃ role, r = RegisterLayout.register role
  · obtain ⟨role, rfl⟩ := assigned
    exact roles role
  · exact frame r (fun role same => assigned ⟨role, same⟩)

end OpenTuring.Equational.SearchProgram
