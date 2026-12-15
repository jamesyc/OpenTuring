module
public import OpenTuring.Theory.NF.FiniteBasis.Relations
public import OpenTuring.Logic.Membership

/-! Finite assignment codes and their coordinate graphs. Each set is
compiled from the finite NF operations, including all coordinate lifts. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteBasis
open OpenTuring.Logic.Membership
variable {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)

def raise : Nat → V → V
  | 0,x => x
  | n+1,x => basis.singleton (raise n x)

theorem raise_add (m n : Nat) (x : V) : basis.raise (m+n) x = basis.raise m (basis.raise n x) := by
  induction m with
  | zero => simp only [Nat.zero_add,raise]
  | succ m ih => simpa only [Nat.succ_add,raise] using congrArg basis.singleton ih

theorem raise_two (n : Nat) (x : V) :
    basis.raise (n+2) x = basis.singleton (basis.singleton (basis.raise n x)) := rfl

theorem raise_injective (n : Nat) {x y : V} (same : basis.raise n x = basis.raise n y) : x = y := by
  induction n with
  | zero => exact same
  | succ n ih => exact ih (basis.singleton_injective same)

def singletonIterate : Nat → V → V
  | 0,x => x
  | n+1,x => basis.singletons (singletonIterate n x)

theorem mem_singletonIterate (n : Nat) (x p : V) :
    E p (basis.singletonIterate n x) ↔ ∃ a, p = basis.raise n a ∧ E a x := by
  induction n generalizing p with
  | zero => exact ⟨fun h => ⟨p,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  | succ n ih =>
    rw [singletonIterate,basis.mem_singletons]
    constructor
    · rintro ⟨q,rfl,member⟩
      obtain ⟨a,rfl,ha⟩ := (ih q).mp member
      exact ⟨a,rfl,ha⟩
    · rintro ⟨a,rfl,ha⟩
      exact ⟨basis.raise n a,rfl,(ih _).mpr ⟨a,rfl,ha⟩⟩

def desingletonIterate : Nat → V → V
  | 0,x => x
  | n+1,x => basis.desingletons (desingletonIterate n x)

theorem mem_desingletonIterate (n : Nat) (x p : V) :
    E p (basis.desingletonIterate n x) ↔ E (basis.raise n p) x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [desingletonIterate,basis.mem_desingletons,ih]
    have same : basis.raise n (basis.singleton p) = basis.raise (n+1) p :=
      (basis.raise_add n 1 p).symm
    exact same ▸ Iff.rfl

def assignmentCode : List Nat → (Nat → V) → V
  | [],_ => basis.universal
  | t::types,env => basis.pair (basis.raise (t+2*types.length) (env 0))
      (assignmentCode types (fun i => env (i+1)))

theorem assignmentCode_congr (types : List Nat) {first second : Nat → V}
    (same : ∀ i, i < types.length → first i = second i) :
    basis.assignmentCode types first = basis.assignmentCode types second := by
  induction types generalizing first second with
  | nil => rfl
  | cons t types ih =>
    simp only [assignmentCode]
    rw [same 0 (by simp)]
    rw [ih (fun i hi => same (i+1) (by simpa using Nat.succ_lt_succ hi))]

theorem assignmentCode_injective (types : List Nat) {first second : Nat → V}
    (same : basis.assignmentCode types first = basis.assignmentCode types second) :
    ∀ i, i < types.length → first i = second i := by
  induction types generalizing first second with
  | nil => intro i hi; exact (Nat.not_lt_zero i hi).elim
  | cons t types ih =>
    obtain ⟨head,tail⟩ := basis.pair_injective same
    intro i hi
    cases i with
    | zero => exact basis.raise_injective _ head
    | succ i => exact ih tail i (Nat.lt_of_succ_lt_succ hi)

def assignments : List Nat → V
  | [] => basis.singleton basis.universal
  | t::types => basis.product (basis.singletonIterate (t+2*types.length) basis.universal)
      (assignments types)

theorem mem_assignments (types : List Nat) (p : V) :
    E p (basis.assignments types) ↔ ∃ env : Nat → V, p = basis.assignmentCode types env := by
  induction types generalizing p with
  | nil =>
    rw [assignments,basis.mem_singleton]
    exact ⟨fun h => ⟨fun _ => basis.universal,h⟩,fun ⟨_,h⟩ => h⟩
  | cons t types ih =>
    rw [assignments,basis.mem_product]
    constructor
    · rintro ⟨x,y,rfl,hx,hy⟩
      obtain ⟨a,rfl,_⟩ := (basis.mem_singletonIterate _ _ _).mp hx
      obtain ⟨env,rfl⟩ := (ih _).mp hy
      exact ⟨pushValue env a,rfl⟩
    · rintro ⟨env,rfl⟩
      exact ⟨_,_,rfl,(basis.mem_singletonIterate _ _ _).mpr
        ⟨env 0,rfl,basis.mem_universal _⟩,(ih _).mpr ⟨fun i => env (i+1),rfl⟩⟩

theorem assignmentCode_mem (types : List Nat) (env : Nat → V) :
    E (basis.assignmentCode types env) (basis.assignments types) :=
  (basis.mem_assignments _ _).mpr ⟨env,rfl⟩

def projection : List Nat → Nat → V
  | [],_ => basis.empty
  | t::types,0 => basis.inter (basis.firstLift basis.identity) (basis.rightCylinder (basis.assignments (t::types)))
  | t::types,i+1 => basis.inter (basis.secondLift (projection types i)) (basis.rightCylinder (basis.assignments (t::types)))

theorem projection_shape (types : List Nat) (i : Nat) {p : V}
    (member : E p (basis.projection types i)) :
    ∃ value env, p = basis.pair value (basis.assignmentCode types env) := by
  cases types with
  | nil => exact (basis.not_mem_empty p member).elim
  | cons t types =>
    have within : E p (basis.rightCylinder (basis.assignments (t::types))) := by
      cases i <;> exact ((basis.mem_inter _ _ _).mp member).2
    obtain ⟨value,code,rfl,hcode⟩ := (basis.mem_rightCylinder _ _).mp within
    obtain ⟨env,rfl⟩ := (basis.mem_assignments _ _).mp hcode
    exact ⟨value,env,rfl⟩

theorem projection_at (types : List Nat) (i : Nat) (inScope : i < types.length)
    (env : Nat → V) (value : V) :
    E (basis.pair value (basis.assignmentCode types env)) (basis.projection types i) ↔
      value = basis.raise (types.getD i 0 + 2*types.length) (env i) := by
  induction types generalizing i env value with
  | nil => exact (Nat.not_lt_zero _ inScope).elim
  | cons t types ih =>
    have codeMember := basis.assignmentCode_mem (t::types) env
    cases i with
    | zero =>
      rw [projection,basis.mem_inter]
      constructor
      · rintro ⟨member,_⟩
        obtain ⟨a,b,c,shape,edge⟩ := (basis.mem_firstLift _ _).mp member
        obtain ⟨shapeValue,shapeCode⟩ := basis.pair_injective shape
        obtain ⟨sameB,sameC⟩ := basis.pair_injective shapeCode
        obtain rfl := (basis.pair_mem_identity _ _).mp edge
        rw [← sameB] at shapeValue
        change value = basis.raise (t+2*(types.length+1)) (env 0)
        have exponent : t+2*(types.length+1) = (t+2*types.length)+2 := by omega
        rw [exponent]
        exact shapeValue
      · intro same
        refine ⟨(basis.mem_firstLift _ _).mpr ?_,(basis.pair_mem_rightCylinder _ _ _).mpr codeMember⟩
        refine ⟨basis.raise (t+2*types.length) (env 0),
          basis.raise (t+2*types.length) (env 0),basis.assignmentCode types (fun j => env (j+1)),
          ?_,(basis.pair_mem_identity _ _).mpr rfl⟩
        change basis.pair value (basis.assignmentCode (t::types) env) = _
        rw [same]
        have exponent : t+2*(types.length+1) = (t+2*types.length)+2 := by omega
        simp only [assignmentCode,List.getD_cons_zero,List.length_cons,exponent,raise]
    | succ i =>
      have within : i < types.length := Nat.lt_of_succ_lt_succ inScope
      rw [projection,basis.mem_inter]
      constructor
      · rintro ⟨member,_⟩
        obtain ⟨a,b,c,shape,edge⟩ := (basis.mem_secondLift _ _).mp member
        obtain ⟨shapeValue,shapeCode⟩ := basis.pair_injective shape
        obtain ⟨sameB,sameC⟩ := basis.pair_injective shapeCode
        rw [← sameC] at edge
        have coordinate := (ih i within (fun j => env (j+1)) a).mp edge
        rw [coordinate] at shapeValue
        change value = basis.raise (types.getD i 0+2*(types.length+1)) (env (i+1))
        have exponent : types.getD i 0+2*(types.length+1) = (types.getD i 0+2*types.length)+2 := by omega
        rw [exponent]
        exact shapeValue
      · intro same
        refine ⟨(basis.mem_secondLift _ _).mpr ?_,(basis.pair_mem_rightCylinder _ _ _).mpr codeMember⟩
        refine ⟨basis.raise (types.getD i 0 + 2*types.length) (env (i+1)),
          basis.raise (t+2*types.length) (env 0),basis.assignmentCode types (fun j => env (j+1)),?_,
          (ih i within (fun j => env (j+1)) _).mpr rfl⟩
        rw [same]
        have exponent : types.getD i 0+2*(types.length+1) = (types.getD i 0+2*types.length)+2 := by omega
        simp only [assignmentCode,List.getD_cons_succ,List.length_cons,exponent,raise]

theorem mem_projection (types : List Nat) (i : Nat) (inScope : i < types.length) (p : V) :
    E p (basis.projection types i) ↔ ∃ env : Nat → V,
      p = basis.pair (basis.raise (types.getD i 0+2*types.length) (env i)) (basis.assignmentCode types env) := by
  constructor
  · intro member
    obtain ⟨value,env,rfl⟩ := basis.projection_shape types i member
    have coordinate := (basis.projection_at types i inScope env value).mp member
    exact ⟨env,congrArg (fun x => basis.pair x (basis.assignmentCode types env)) coordinate⟩
  · rintro ⟨env,rfl⟩
    exact (basis.projection_at types i inScope env _).mpr rfl

end OpenTuring.Theory.NF.FiniteBasis
