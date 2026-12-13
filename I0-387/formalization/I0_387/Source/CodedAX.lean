module
public import OpenTuring.Calculus.SevenHead.Books.Basic
public import I0_387.Source.ProofRules
public import OpenTuring.Calculus.SevenHead.Generic.RestrictedImplication

@[expose] public section

/-! The two concrete AX presentations on internally coded proof books.
Parameter values, earlier-line indices and book lengths all belong to the
model. Only the displayed fixed proofs for Choice and the rank sentence
need to be supplied when the two distinguished codes change. -/
namespace I0_387.Source.CodedAX
open OpenTuring.Calculus.SevenHead.Books AX

variable {N : Type}

def operators (K : Constructors N) : Operators N := ⟨K.imp,K.all⟩
def presentation (K : Constructors N) (order : Bool) (choice rank : N) : Presentation N :=
  ⟨choice,rank,axHeads K order,axGuard K order⟩

abbrev Prov (B : Sequences N) (K : Constructors N) (ord : Bool) (choice rank : N) :=
  Proves B (operators K) (presentation K ord choice rank)

private theorem head_iff (K : Constructors N) (order : Bool) (a b c x f : N) :
    f ∈ axHeads K order a b c x ↔ f ∈ heads K a b c x := by
  cases order
  · rfl
  · exact (reorder_perm K a b c x).mem_iff

private theorem from_imp (B : Sequences N) (K : Constructors N) (ord choice rank) {f}
    (d : Implicational.Proof K.imp [] f) : Prov B K ord choice rank f := by
  let P := Prov B K ord choice rank
  have basis := OpenTuring.Calculus.SevenHead.RestrictedImplication.ofSingle (P:=P) K.imp Proves.mp fun a b c x =>
    Proves.single (.head c x a b _ ((head_iff K ord _ _ _ _ _).mpr (by simp [heads])))
  exact Implicational.applyClosed d P (fun a b => (OpenTuring.Calculus.SevenHead.RestrictedImplication.k basis a b).down)
    (fun a b c => (OpenTuring.Calculus.SevenHead.RestrictedImplication.s basis a b c).down) fun imp arg => Proves.mp arg imp

private theorem bundle_conversion (B : Sequences N) (K : Constructors N) (src dst choice rank) (a b c : N) :
    Prov B K dst choice rank (K.imp (axGuard K dst a b c) (axGuard K src a b c)) := by
  apply from_imp
  cases src <;> cases dst
  · exact impProof% fun h => h
  · exact new_to_old K _
  · exact old_to_new K _
  · exact impProof% fun h => h

theorem substitute (B : Sequences N) (K : Constructors N) {src dst choice rank choice' rank' f}
    (induct : LineInduction B (Prov B K dst choice' rank'))
    (choiceProof : Prov B K dst choice' rank' choice) (rankProof : Prov B K dst choice' rank' rank)
    (book : Prov B K src choice rank f) : Prov B K dst choice' rank' f := by
  apply OpenTuring.Calculus.SevenHead.Books.substitute (B:=B) (K:=operators K)
    (old:=presentation K src choice rank) (new:=presentation K dst choice' rank') _ induct book
  exact ⟨choiceProof,rankProof, fun a b c x v h =>
    (head_iff K dst _ _ _ _ _).mpr ((head_iff K src _ _ _ _ _).mp h),
    fun a b c _ _ => bundle_conversion B K src dst choice' rank' a b c⟩

theorem order_iff (B : Sequences N) (K : Constructors N) (choice rank f)
    (induct : ∀ o, LineInduction B (Prov B K o choice rank)) :
    Prov B K false choice rank f ↔ Prov B K true choice rank f :=
  ⟨substitute B K (induct true) (Proves.single .firstAxiom) (Proves.single .secondAxiom),
   substitute B K (induct false) (Proves.single .firstAxiom) (Proves.single .secondAxiom)⟩

end I0_387.Source.CodedAX
