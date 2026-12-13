module
public import I0_387.Arithmetic.Control

/-! Finite controller refinements compose without making an arithmetic
model's execution clock external. Local halt/undefined continuations are
allowed; each actual increment and decrement must still be matched. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Instr successors)

private theorem StepClosed.inc {p q : Program Nat Nat} {r : Nat × Nat → Prop}
    (closed : StepClosed p q r) {a b i next} (member : r (a,b))
    (row : p a = some (.inc i next)) : ∃ target, q b = some (.inc i target) ∧ r (next,target) := by
  obtain ⟨ns,ok,related⟩ := closed (a,b) member _ row (by simp)
  cases other : q b with
  | none => simp [successors,row,other] at ok
  | some op =>
    cases op <;> simp [successors,row,other] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rename_i target
    exact ⟨target,rfl,related _ (by simp)⟩

private theorem StepClosed.dec {p q : Program Nat Nat} {r : Nat × Nat → Prop}
    (closed : StepClosed p q r) {a b i yes no} (member : r (a,b))
    (row : p a = some (.dec i no yes)) :
    ∃ target other, q b = some (.dec i other target) ∧ r (yes,target) ∧ r (no,other) := by
  obtain ⟨ns,ok,related⟩ := closed (a,b) member _ row (by simp)
  cases otherRow : q b with
  | none => simp [successors,row,otherRow] at ok
  | some op =>
    cases op <;> simp [successors,row,otherRow] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rename_i zeroTarget positiveTarget
    exact ⟨positiveTarget,zeroTarget,rfl,related _ (by simp),related _ (by simp)⟩

def compose (left right : List (Nat × Nat)) : List (Nat × Nat) :=
  left.flatMap fun x => (right.filter fun y => x.2 == y.1).map fun y => (x.1,y.2)

theorem mem_compose {left right : List (Nat × Nat)} {a c} :
    (a,c) ∈ compose left right ↔ ∃ b, (a,b) ∈ left ∧ (b,c) ∈ right := by
  simp only [compose,List.mem_flatMap,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨x,y⟩,left,⟨v,w⟩,⟨right,same⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have equal : y = v := same
    subst v
    exact ⟨y,left,right⟩
  · rintro ⟨b,left,right⟩
    exact ⟨(a,b),left,(b,c),⟨right,rfl⟩,rfl⟩

theorem compose_closed {p q r : Program Nat Nat} {left right : List (Nat × Nat)}
    (first : StepClosed p q (fun n => n ∈ left))
    (last : StepClosed q r (fun n => n ∈ right)) :
    StepClosed p r (fun n => n ∈ compose left right) := by
  rintro ⟨a,c⟩ member op row live
  obtain ⟨b,ab,bc⟩ := mem_compose.mp member
  cases op with
  | halt => exact (live rfl).elim
  | inc i next =>
    obtain ⟨middle,qr,ar⟩ := first.inc ab row
    obtain ⟨target,rr,cr⟩ := last.inc bc qr
    refine ⟨[(next,target)],by simp [successors,row,rr],?_⟩
    intro y hy
    have eq : y = (next,target) := by simpa using hy
    subst y
    exact mem_compose.mpr ⟨middle,ar,cr⟩
  | dec i no yes =>
    obtain ⟨my,mn,qr,ay,an⟩ := first.dec ab row
    obtain ⟨ty,tn,rr,cy,cn⟩ := last.dec bc qr
    refine ⟨[(no,tn),(yes,ty)],by simp [successors,row,rr],?_⟩
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact mem_compose.mpr ⟨mn,an,cn⟩
    · exact mem_compose.mpr ⟨my,ay,cy⟩

def graph (domain : List Nat) (f : Nat → Nat) : List (Nat × Nat) := domain.map fun a => (a,f a)

theorem mem_graph {domain : List Nat} {f : Nat → Nat} {a b} :
    (a,b) ∈ graph domain f ↔ a ∈ domain ∧ b = f a := by
  simp [graph,Prod.mk.injEq,eq_comm]

theorem graph_closed {p q : Program Nat Nat} {domain : List Nat} {f : Nat → Nat}
    (incs : ∀ a ∈ domain, ∀ i b, p a = some (.inc i b) → q (f a) = some (.inc i (f b)) ∧ b ∈ domain)
    (decs : ∀ a ∈ domain, ∀ i b c, p a = some (.dec i c b) →
      q (f a) = some (.dec i (f c) (f b)) ∧ b ∈ domain ∧ c ∈ domain) :
    StepClosed p q (fun n => n ∈ graph domain f) := by
  rintro ⟨a,x⟩ member op row live
  obtain ⟨ha,rfl⟩ := mem_graph.mp member
  cases op with
  | halt => exact (live rfl).elim
  | inc i b =>
    obtain ⟨qr,hb⟩ := incs a ha i b row
    refine ⟨[(b,f b)],by simp [successors,row,qr],?_⟩
    intro y hy
    have eq : y = (b,f b) := by simpa using hy
    subst y
    exact mem_graph.mpr ⟨hb,rfl⟩
  | dec i c b =>
    obtain ⟨qr,hb,hc⟩ := decs a ha i b c row
    refine ⟨[(c,f c),(b,f b)],by simp [successors,row,qr],?_⟩
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact mem_graph.mpr ⟨hc,rfl⟩
    · exact mem_graph.mpr ⟨hb,rfl⟩

open I0_387Native.Physical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem at_compose {left right : List (Nat × Nat)} {start : V} {a s} :
    At (compose left right) start a s ↔ ∃ b, (a,b) ∈ left ∧ At right start b s := by
  constructor
  · rintro ⟨c,linked,run⟩
    obtain ⟨b,left,right⟩ := mem_compose.mp linked
    exact ⟨b,left,c,right,run⟩
  · rintro ⟨b,left,c,right,run⟩
    exact ⟨c,mem_compose.mpr ⟨b,left,right⟩,run⟩

theorem at_graph {domain : List Nat} {f : Nat → Nat} {nodes : List (Nat × Nat)} {start : V} {a s} :
    At (compose (graph domain f) nodes) start a s ↔ a ∈ domain ∧ At nodes start (f a) s := by
  rw [at_compose]
  simp only [mem_graph]
  exact ⟨fun ⟨_,⟨ha,rfl⟩,h⟩ => ⟨ha,h⟩,fun ⟨ha,h⟩ => ⟨f a,⟨ha,rfl⟩,h⟩⟩

end I0_387Native.Program
