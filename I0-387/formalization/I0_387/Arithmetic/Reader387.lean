module
public import I0_387.Arithmetic.Observed
public import I0_387.SourceControl


/-! The four actual source readers use one shared split/restore/add proof. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open I0_387.SourceControl (sourceStep)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def sites (addresses : List Nat) (i : Nat) : Nat := addresses[i]?.getD 0
def restoreSite (site : Nat → Nat) : Nat → Nat
  | 0 => site 5 | 1 => site 6 | _ => site 7
def emitSite (site : Nat → Nat) : Nat → Nat
  | 0 => site 7 | 1 => site 8 | _ => site 9

structure ReaderRows (p : Program Nat Nat) (site : Nat → Nat) (src dst : Nat) : Prop where
  split : Observes (splitCode src 6 7) p site 6
  restore : Observes (transferCode 7 src) p (restoreSite site) 3
  emit : Observes (transferCode 6 dst) p (emitSite site) 3

instance {p site src dst} : Decidable (ReaderRows p site src dst) :=
  decidable_of_iff (Observes (splitCode src 6 7) p site 6 ∧
    Observes (transferCode 7 src) p (restoreSite site) 3 ∧
    Observes (transferCode 6 dst) p (emitSite site) 3)
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

noncomputable def readFields (src dst : Nat) (s : Store V) : Store V :=
  OpenTuring.Store.set (OpenTuring.Store.set s src (cantorRight (s src))) dst (s dst+cantorLeft (s src))

theorem Seen.read_layout {p nodes site src dst start s}
    (here : Seen p nodes start (site 0) (s : Store V))
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    (rows : ReaderRows p site src dst)
    (src6 : src ≠ 6) (src7 : src ≠ 7) (dst6 : dst ≠ 6) (dst7 : dst ≠ 7)
    (distinct : src ≠ dst) (clear6 : s 6 = 0) (clear7 : s 7 = 0) :
    Seen p nodes start (site 9) (readFields src dst s) := by
  let unpacked := unpaired 6 7 (OpenTuring.Store.set s src 0) (s src)
  have split : Seen p nodes start (site 5) unpacked := by
    simpa only [unpacked,clear6,clear7,cantor_zero,zero_add] using
      here.splitting closed rows.split src6 src7 (by decide)
  let restored := OpenTuring.Store.set (OpenTuring.Store.set unpacked 7 0) src (unpacked src+unpacked 7)
  have restore : Seen p nodes start (site 7) restored :=
    split.move closed rows.restore src7.symm
  have emitted := restore.move closed rows.emit dst6.symm
  have output : OpenTuring.Store.set (OpenTuring.Store.set restored 6 0) dst (restored dst+restored 6) = readFields src dst s := by
    funext i
    by_cases hs : i = src <;> by_cases hd : i = dst <;> by_cases h6 : i = 6 <;> by_cases h7 : i = 7 <;>
      simp_all [readFields,restored,unpacked,unpaired,OpenTuring.Store.set,src6.symm,src7.symm,dst6.symm,dst7.symm,distinct.symm]
  exact output ▸ emitted

inductive Reader where
  | selector | operand | pop | axiomInput
  deriving DecidableEq

def Reader.site : Reader → Nat → Nat
  | .selector => sites [160,1288,2578,1290,1291,162,163,328,329,660]
  | .operand => sites [660,5288,10578,5290,5291,662,663,166,167,42]
  | .pop => sites [22104,176840,353682,176842,176843,22106,22107,11054,11055,16]
  | .axiomInput => sites [2827400,22619208,45238418,22619210,22619211,2827402,2827403,1413702,1413703,11309632]

def Reader.source : Reader → Nat
  | .pop => 2 | _ => 8

def Reader.destination : Reader → Nat
  | .selector => 3 | .operand => 4 | _ => 5

set_option maxRecDepth 10000 in
private theorem reader_rows (r : Reader) : ReaderRows sourceStep r.site r.source r.destination := by
  cases r <;> decide +kernel

theorem Seen.read {nodes start s} (r : Reader)
    (here : Seen sourceStep nodes start (r.site 0) (s : Store V))
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes))
    (clear6 : s 6 = 0) (clear7 : s 7 = 0) :
    Seen sourceStep nodes start (r.site 9) (readFields r.source r.destination s) :=
  here.read_layout closed (reader_rows r) (by cases r <;> decide) (by cases r <;> decide)
    (by cases r <;> decide) (by cases r <;> decide) (by cases r <;> decide) clear6 clear7

end I0_387Native.Program
