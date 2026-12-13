module

public import OpenTuring.RegisterMachine.Tree

@[expose] public section

namespace OpenTuring.RegisterMachine

universe u

/-- Children refer only to earlier nodes, enforcing acyclicity at construction. -/
inductive IndexedNode (R before : Nat) where
  | leaf (op : DAGPrim R)
  | branch (left right : Fin before)

structure IndexedDAG (R count : Nat) where
  node (index : Fin count) : IndexedNode R index.val

namespace IndexedDAG

variable {R count : Nat} (graph : IndexedDAG R count)

def nodeCount (_ : IndexedDAG R count) : Nat := count

def earlier (parent : Fin count) (child : Fin parent.val) : Fin count :=
  ⟨child.val, Nat.lt_trans child.isLt parent.isLt⟩

def unfoldTree (index : Fin count) : ProgramTree R :=
  match graph.node index with
  | .leaf op => .leaf op
  | .branch left right => .branch (unfoldTree (earlier index left)) (unfoldTree (earlier index right))
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

def leafCount (index : Fin count) : Nat :=
  match graph.node index with
  | .leaf _ => 1
  | .branch left right => leafCount (earlier index left) + leafCount (earlier index right)
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

theorem unfold_size (index : Fin count) : (graph.unfoldTree index).size = graph.leafCount index := by
  rw [unfoldTree, leafCount]
  cases graph.node index with
  | leaf => rfl
  | branch left right =>
    rw [ProgramTree.branch_size, unfold_size (earlier index left), unfold_size (earlier index right)]
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

/-- A proposed cache is checked by a local equation at each node. -/
structure CheckedCounts where
  atNode : Fin count → Nat
  valid : ∀ i, atNode i = match graph.node i with
    | .leaf _ => 1
    | .branch left right => atNode (earlier i left) + atNode (earlier i right)

theorem CheckedCounts.eq_leafCount (cache : graph.CheckedCounts) (i : Fin count) :
    cache.atNode i = graph.leafCount i := by
  rw [cache.valid i, leafCount]
  cases graph.node i with
  | leaf => rfl
  | branch left right =>
    dsimp only
    rw [CheckedCounts.eq_leafCount cache (earlier i left), CheckedCounts.eq_leafCount cache (earlier i right)]
termination_by i.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

/-- Every node of a valid DAG expands to at least one instruction. -/
theorem CheckedCounts.positive (cache : graph.CheckedCounts) (index : Fin count) :
    0 < cache.atNode index := by
  have valid := cache.valid index
  cases node : graph.node index with
  | leaf =>
    simp only [node] at valid
    rw [valid]
    exact Nat.zero_lt_one
  | branch left right =>
    have positive := CheckedCounts.positive cache (earlier index left)
    simp only [node] at valid
    rw [valid]
    exact Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _)
termination_by index.val
decreasing_by exact left.isLt

/-- Build shared-node counts in index order. Every child index refers to an
already computed entry, so this construction does not unfold shared subgraphs. -/
def countArray : Array Nat :=
  (List.finRange count).foldl (fun counts index =>
    counts.push (match graph.node index with
      | .leaf _ => 1
      | .branch left right => counts[left.val]! + counts[right.val]!)) #[]

/-- Verify local cache equations and retain their proof with the computed data. -/
def checkCounts (counts : Array Nat) : Except String graph.CheckedCounts :=
  if counts.size ≠ count then .error "count cache has the wrong length" else
    let atNode := fun index : Fin count => counts[index.val]!
    if valid : ∀ i, atNode i = match graph.node i with
      | .leaf _ => 1
      | .branch left right => atNode (earlier i left) + atNode (earlier i right) then
      .ok ⟨atNode, valid⟩
    else .error "count cache violates a node equation"

/-- Compute and validate a reusable cache once, before resolving leaves or paths. -/
def prepare : Except String graph.CheckedCounts := graph.checkCounts graph.countArray

def lookupAux (countAt : Fin count → Nat) (index : Fin count) (pc : Nat)
    (prefixRev : List Bool) : Option (List Bool × DAGPrim R) :=
  match graph.node index with
  | .leaf op => if pc = 0 then some (prefixRev.reverse, op) else none
  | .branch left right =>
    let limit := countAt (earlier index left)
    if pc < limit then lookupAux countAt (earlier index left) pc (false :: prefixRev)
    else lookupAux countAt (earlier index right) (pc - limit) (true :: prefixRev)
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

/-- Resolve a leaf by index without constructing the unfolded tree. -/
def lookupUncached (index : Fin count) (pc : Nat) : Option (List Bool × DAGPrim R) :=
  graph.lookupAux graph.leafCount index pc []

/-- Use checked counts to resolve a leaf without recounting child subgraphs. -/
def lookup (cache : graph.CheckedCounts) (index : Fin count)
    (pc : Nat) : Option (List Bool × DAGPrim R) :=
  graph.lookupAux cache.atNode index pc []

private theorem lookupAux_eq_unfoldTree (index : Fin count) (pc : Nat) (prefixRev : List Bool) :
    graph.lookupAux graph.leafCount index pc prefixRev =
      (graph.unfoldTree index).nthSiteAux pc prefixRev := by
  rw [lookupAux, unfoldTree]
  cases graph.node index with
  | leaf => rfl
  | branch left right =>
    simp only [ProgramTree.branch, ProgramTree.nthSiteAux, unfold_size]
    split
    · exact lookupAux_eq_unfoldTree (earlier index left) _ _
    · exact lookupAux_eq_unfoldTree (earlier index right) _ _
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

theorem lookupUncached_eq_unfoldTree (index : Fin count) (pc : Nat) :
    graph.lookupUncached index pc = (graph.unfoldTree index).nthSite pc := lookupAux_eq_unfoldTree graph index pc []

theorem lookup_eq_unfoldTree (cache : graph.CheckedCounts) (index : Fin count) (pc : Nat) :
    graph.lookup cache index pc = (graph.unfoldTree index).nthSite pc := by
  have same : cache.atNode = graph.leafCount := funext (CheckedCounts.eq_leafCount graph cache)
  rw [lookup, same]
  exact graph.lookupUncached_eq_unfoldTree index pc

/-- Locate a path directly in the indexed graph using cached subtree sizes. -/
def locate (cache : graph.CheckedCounts) (index : Fin count) (path : List Bool)
    (base : Nat := 0) : Option Nat :=
  match graph.node index with
  | .leaf _ => if path.all (!·) then some base else none
  | .branch left right => match path with
    | [] => some base
    | false :: rest => locate cache (earlier index left) rest base
    | true :: rest => locate cache (earlier index right) rest (base + cache.atNode (earlier index left))
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

theorem locate_eq_unfoldTree (cache : graph.CheckedCounts) (index : Fin count)
    (path : List Bool) (base : Nat) :
    graph.locate cache index path base = (graph.unfoldTree index).locate path base := by
  rw [locate, unfoldTree]
  cases graph.node index with
  | leaf => cases path <;> rfl
  | branch left right =>
    cases path with
    | nil => rfl
    | cons edge rest =>
      cases edge with
      | false => exact locate_eq_unfoldTree cache (earlier index left) rest base
      | true =>
        simpa only [ProgramTree.branch, ProgramTree.locate, unfold_size, CheckedCounts.eq_leafCount]
          using locate_eq_unfoldTree cache (earlier index right) rest
            (base + cache.atNode (earlier index left))
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

/-- Resolve control targets directly against the DAG. The target label domain
uses the stored root count; no expanded tree is built during decoding. -/
def resolveSite {Reg : Type u} (cache : graph.CheckedCounts) (index : Fin count)
    (allocate : Fin R → Reg) (site : List Bool × DAGPrim R) :
    Option (Instruction Reg (Fin (cache.atNode index))) :=
  ProgramTree.resolveWith (cache.atNode index) (fun path => graph.locate cache index path) allocate site

def instruction? {Reg : Type u} (cache : graph.CheckedCounts) (index : Fin count)
    (allocate : Fin R → Reg) (pc : Nat) : Option (Instruction Reg (Fin (cache.atNode index))) :=
  (graph.lookup cache index pc).bind (graph.resolveSite cache index allocate)

/-- Evidence that every program counter resolves directly in this indexed graph.
The allocation may use any caller-selected register domain. -/
structure CheckedProgram {Reg : Type u} (cache : graph.CheckedCounts) (index : Fin count)
    (allocate : Fin R → Reg) : Type where
  resolves : ∀ pc : Fin (cache.atNode index),
    (graph.instruction? cache index allocate pc.val).isSome = true

/-- A contextual resolution proof for one subtree. It can be reused under a
quantified path context; it never enumerates the unfolded program-counter range. -/
def ResolvedSubtree {Reg : Type u} (cache : graph.CheckedCounts) (root : Fin count)
    (allocate : Fin R → Reg) (index : Fin count) (prefixRev : List Bool) : Prop :=
  ∀ pc < cache.atNode index,
    ((graph.lookupAux cache.atNode index pc prefixRev).bind
      (graph.resolveSite cache root allocate)).isSome = true

namespace ResolvedSubtree

/-- A leaf needs only its local target-resolution obligation. -/
theorem leaf {Reg : Type u} {cache : graph.CheckedCounts} {root index : Fin count}
    {allocate : Fin R → Reg} {prefixRev : List Bool} {op : DAGPrim R}
    (node : graph.node index = .leaf op)
    (resolved : (graph.resolveSite cache root allocate (prefixRev.reverse, op)).isSome = true) :
    graph.ResolvedSubtree cache root allocate index prefixRev := by
  intro pc bound
  have count : cache.atNode index = 1 := by simpa only [node] using cache.valid index
  have zero : pc = 0 := by omega
  simpa only [lookupAux, node, zero, ↓reduceIte, Option.bind_some] using resolved

/-- Compose child proofs at a branch. Shared child proofs may be abstract in
`prefixRev`, so repeated DAG nodes need not be checked at every expanded PC. -/
theorem branch {Reg : Type u} {cache : graph.CheckedCounts} {root index : Fin count}
    {allocate : Fin R → Reg} {prefixRev : List Bool} {left right : Fin index.val}
    (node : graph.node index = .branch left right)
    (leftResolved : graph.ResolvedSubtree cache root allocate (earlier index left) (false :: prefixRev))
    (rightResolved : graph.ResolvedSubtree cache root allocate (earlier index right) (true :: prefixRev)) :
    graph.ResolvedSubtree cache root allocate index prefixRev := by
  intro pc bound
  have count : cache.atNode index =
      cache.atNode (earlier index left) + cache.atNode (earlier index right) := by
    simpa only [node] using cache.valid index
  rw [lookupAux, node]
  by_cases side : pc < cache.atNode (earlier index left)
  · simpa only [side, ↓reduceIte] using leftResolved pc side
  · simpa only [side, ↓reduceIte] using
      rightResolved (pc - cache.atNode (earlier index left)) (by omega)

end ResolvedSubtree

/-- Construct a total program compositionally from the root's subtree proof.
The resulting program has the same interface as one returned by `checkProgram`. -/
def CheckedProgram.ofSubtree {Reg : Type u} {cache : graph.CheckedCounts} {root : Fin count}
    {allocate : Fin R → Reg} (resolved : graph.ResolvedSubtree cache root allocate root []) :
    graph.CheckedProgram cache root allocate :=
  ⟨fun pc => resolved pc.val pc.isLt⟩

/-- Validate all PCs without constructing the unfolded tree. Failure lists the
unresolved program counters in ascending order. This costs one check per expanded PC. For highly shared DAGs, use
`CheckedProgram.ofSubtree` with compositional `ResolvedSubtree` proofs. Both
checked values can be reused for any number of instruction reads. -/
def checkProgram {Reg : Type u} (cache : graph.CheckedCounts) (index : Fin count)
    (allocate : Fin R → Reg) : Except (List Nat) (graph.CheckedProgram cache index allocate) :=
  if resolves : ∀ pc : Fin (cache.atNode index),
      (graph.instruction? cache index allocate pc.val).isSome = true then
    .ok ⟨resolves⟩
  else .error ((List.finRange (cache.atNode index)).filterMap fun pc =>
    if (graph.instruction? cache index allocate pc.val).isSome then none else some pc.val)

variable {graph}

/-- A total indexed program backed by checked direct resolution; no failure policy
or expanded tree is used to obtain its instructions. -/
def CheckedProgram.program {Reg : Type u} {cache : graph.CheckedCounts} {index : Fin count}
    {allocate : Fin R → Reg} (checked : graph.CheckedProgram cache index allocate) :
    Program Reg (Fin (cache.atNode index)) :=
  fun pc => (graph.instruction? cache index allocate pc.val).get (checked.resolves pc)

theorem CheckedProgram.program_resolves {Reg : Type u} {cache : graph.CheckedCounts} {index : Fin count}
    {allocate : Fin R → Reg} (checked : graph.CheckedProgram cache index allocate)
    (pc : Fin (cache.atNode index)) :
    graph.instruction? cache index allocate pc.val = some (checked.program pc) :=
  (Option.some_get (checked.resolves pc)).symm

variable (graph)

private theorem resolveBind_size {Reg : Type u} {R : Nat} (left right : Nat) (same : left = right)
    (sites : Option (List Bool × DAGPrim R)) (locate : List Bool → Option Nat) (allocate : Fin R → Reg) :
    HEq (sites.bind fun site => ProgramTree.resolveWith left locate allocate site)
      (sites.bind fun site => ProgramTree.resolveWith right locate allocate site) := by
  cases same
  rfl

theorem instruction?_eq_unfoldTree {Reg : Type u} (cache : graph.CheckedCounts) (index : Fin count)
    (allocate : Fin R → Reg) (pc : Nat) :
    HEq (graph.instruction? cache index allocate pc) ((graph.unfoldTree index).instruction? allocate pc) := by
  unfold instruction? ProgramTree.instruction? resolveSite ProgramTree.resolveSite
  rw [lookup_eq_unfoldTree]
  have sizes : cache.atNode index = (graph.unfoldTree index).size :=
    (cache.eq_leafCount graph index).trans (graph.unfold_size index).symm
  simp only [locate_eq_unfoldTree]
  exact resolveBind_size _ _ sizes _ _ _

/-- DAG unfolding always computes valid cached counts. Control targets are
checked by the shared resolver, including the meaningful zero-depth forms. -/
theorem unfold_wellFormed (index : Fin count) : (graph.unfoldTree index).wellFormed = true := by
  rw [unfoldTree]
  cases h : graph.node index with
  | leaf op => rfl
  | branch left right =>
    simp only [ProgramTree.branch_wellFormed, unfold_wellFormed (earlier index left),
      unfold_wellFormed (earlier index right), Bool.and_self]
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

private theorem isSome_eq_of_heq {F : Nat → Type u} {left right : Nat}
    (sizes : left = right) {a : Option (F left)} {b : Option (F right)}
    (same : HEq a b) : a.isSome = b.isSome := by
  cases sizes
  cases eq_of_heq same
  rfl

/-- A checked DAG and its tree representation enforce the same resolution
contract. This proof does not run the unfolded tree's checker. -/
theorem CheckedProgram.unfold_resolved {cache : graph.CheckedCounts} {index : Fin count}
    (checked : graph.CheckedProgram cache index (id : Fin R → Fin R)) :
    (graph.unfoldTree index).resolutionError? = none := by
  apply ((graph.unfoldTree index).resolutionError?_eq_none_iff (fun _ => true)).mpr
  refine ⟨graph.unfold_wellFormed index, ?_⟩
  intro pc _
  have sizes : cache.atNode index = (graph.unfoldTree index).size :=
    (cache.eq_leafCount graph index).trans (graph.unfold_size index).symm
  have fits : pc.val < cache.atNode index := by rw [sizes]; exact pc.isLt
  have same := isSome_eq_of_heq (F := fun n => Instruction (Fin R) (Fin n)) sizes
    (graph.instruction?_eq_unfoldTree cache index id pc.val)
  rw [← same]
  exact checked.resolves ⟨pc.val, fits⟩

end IndexedDAG
end OpenTuring.RegisterMachine
