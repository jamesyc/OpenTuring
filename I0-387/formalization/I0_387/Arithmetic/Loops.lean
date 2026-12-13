module
public import I0_387.Arithmetic.Control


/-! Arithmetic induction for register loops. The predicate `At` denotes an
actual literal tape trace through a checked finite control relation. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Closed)
open I0_387Native.Physical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {nodes : List (Nat × Nat)} {p : Program Nat Nat}
variable (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))

def scaled (r delta : Store V) (n : V) : Store V := fun i => r i + n * delta i

@[simp] theorem write_at (r : Store V) (i : Nat) (v : V) : OpenTuring.Store.set r i v i = v := by simp [OpenTuring.Store.set]
@[simp] theorem write_other (r : Store V) {i j : Nat} (h : j ≠ i) (v : V) :
    OpenTuring.Store.set r i v j = r j := by simp [OpenTuring.Store.set,h]
@[simp] theorem write_read (r : Store V) (i : Nat) : OpenTuring.Store.set r i (r i) = r := by
  funext j
  by_cases h : j = i <;> simp [OpenTuring.Store.set,h]
@[simp] theorem write_overwrite (r : Store V) (i : Nat) (v w : V) :
    OpenTuring.Store.set (OpenTuring.Store.set r i v) i w = OpenTuring.Store.set r i w := by
  funext j
  by_cases h : j = i <;> simp [OpenTuring.Store.set,h]

include closed

theorem At.accumulate {start : V} {entry body exit src : Nat} {r delta : Store V}
    (here : At nodes start entry r) (test : p entry = some (.dec src exit body))
    (unchanged : delta src = 0)
    (loop : ∀ s, At nodes start body s → At nodes start entry (scaled s delta 1)) :
    At nodes start exit (OpenTuring.Store.set (scaled r delta (r src)) src 0) := by
  let states (n : V) := OpenTuring.Store.set (scaled r delta n) src (r src-n)
  have begins : states 0 = r := by
    funext i
    by_cases h : i = src <;> simp [states,OpenTuring.Store.set,scaled,h]
  have graphs (i : Nat) : 𝚺ᴬ₁-Function₁[V] (fun n => states n i) := by
    by_cases same : i = src <;> simp only [states,OpenTuring.Store.set,scaled,same,ite_true,ite_false] <;> definability
  have step (n : V) (before : n < r src) (there : At nodes start entry (states n)) :
      At nodes start entry (states (n+1)) := by
    let debited := OpenTuring.Store.set (states n) src (r src-(n+1))
    have count : states n src = (r src-(n+1))+1 := by
      simpa only [states,write_at,zero_add,add_zero] using (sub_succ_add_succ before (0 : V)).symm
    have moved : At nodes start body debited := there.decrement_positive closed test count
    have updated : scaled debited delta 1 = states (n+1) := by
      funext i
      by_cases same : i = src
      · subst i; simp [states,debited,scaled,unchanged]
      · simp [states,debited,scaled,OpenTuring.Store.set,same,add_mul,add_assoc]
    exact updated ▸ loop _ moved
  have arrived := At.repeat_at (limit := r src) states graphs (begins.symm ▸ here) step _ (le_refl _)
  have exhausted : states (r src) src = 0 := by simp [states]
  simpa only [states,Arithmetic.sub_self] using arrived.decrement_zero closed test exhausted

theorem At.transfer {start : V} {entry body exit src dst : Nat} {r : Store V}
    (here : At nodes start entry r) (test : p entry = some (.dec src exit body))
    (inc : p body = some (.inc dst entry)) (distinct : src ≠ dst) :
    At nodes start exit (OpenTuring.Store.set (OpenTuring.Store.set r src 0) dst (r dst+r src)) := by
  let delta (i : Nat) : V := if i = dst then 1 else 0
  have body (s : Store V) (there : At nodes start body s) : At nodes start entry (scaled s delta 1) := by
    have update : OpenTuring.Store.set s dst (s dst+1) = scaled s delta 1 := by
      funext i
      by_cases same : i = dst <;> simp [OpenTuring.Store.set,scaled,delta,same]
    exact update ▸ there.increment closed inc
  have complete := here.accumulate closed test (delta := delta) (by simp [delta,distinct]) body
  have update : OpenTuring.Store.set (scaled r delta (r src)) src 0 = OpenTuring.Store.set (OpenTuring.Store.set r src 0) dst (r dst+r src) := by
    funext i
    by_cases first : i = src <;> by_cases second : i = dst <;> simp_all [OpenTuring.Store.set,scaled,delta]
  exact update ▸ complete

theorem At.drain {start : V} {entry exit src : Nat} {r : Store V}
    (here : At nodes start entry r) (test : p entry = some (.dec src exit entry)) :
    At nodes start exit (OpenTuring.Store.set r src 0) := by
  have unchanged (s : Store V) (n : V) : scaled s (fun _ => 0) n = s := by funext i; simp [scaled]
  have complete := here.accumulate closed test (delta := fun _ => 0) rfl
    (fun s there => by simpa only [unchanged] using there)
  simpa only [unchanged] using complete

theorem At.duplicate {start : V} {entry first second exit src a b : Nat} {r : Store V}
    (here : At nodes start entry r) (test : p entry = some (.dec src exit first))
    (incA : p first = some (.inc a second)) (incB : p second = some (.inc b entry))
    (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b) :
    At nodes start exit (OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set r src 0) a (r a+r src)) b (r b+r src)) := by
  let delta (i : Nat) : V := if i = a ∨ i = b then 1 else 0
  have body (s : Store V) (there : At nodes start first s) : At nodes start entry (scaled s delta 1) := by
    let raised := OpenTuring.Store.set s a (s a+1)
    have update : OpenTuring.Store.set raised b (raised b+1) = scaled s delta 1 := by
      funext i
      by_cases left : i = a <;> by_cases right : i = b <;> simp_all [raised,OpenTuring.Store.set,scaled,delta,ab]
    have addA : At nodes start second raised := there.increment closed incA
    exact update ▸ addA.increment closed incB
  have complete := here.accumulate closed test (delta := delta) (by simp [delta,sa,sb]) body
  have update : OpenTuring.Store.set (scaled r delta (r src)) src 0 =
      OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set r src 0) a (r a+r src)) b (r b+r src) := by
    funext i
    by_cases left : i = a <;> by_cases right : i = b <;> by_cases source : i = src <;>
      simp_all [OpenTuring.Store.set,scaled,delta]
  exact update ▸ complete

end I0_387Native.Program
