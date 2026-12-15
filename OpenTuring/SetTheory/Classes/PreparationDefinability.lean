module
public import OpenTuring.SetTheory.Classes.PreparationSyntax

/-! Finite formula witnesses for the complete preparation predicate.
All class parameters are fixed symbols. In particular, the quantification
over finite lengths is bounded by the model's omega, not an external list.
-/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem longHostedSamples_def (host : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.LongHostedSamples host (env i) (env j)) :=
  Definable.boundedAll hi _ (Definable.ex
    ((Definable.atom (S := N.square) host (n := d+2) (i := 0) (j := 0)
      (by omega) (by omega)).and
        ((Definable.subset (N := N) (n := d+2) (i := 0) (j := j+2)
          (by omega) (by omega)).and
            (Definable.ex ((Definable.atom (S := N.square) host (n := d+3) (i := 0) (j := 0)
              (by omega) (by omega)).and
                (Definable.orderTypeWitness (N := N) (d := d+3) (i := 1) (j := 2) (k := 0)
                  (by omega) (by omega) (by omega)))))))

theorem finiteHomogeneity_def {d i j k l : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) (hl : l < d) :
    N.square.Definable d (fun env => N.FiniteHomogeneity (env i) (env j) (env k) (env l)) :=
  Definable.all (Definable.all (Definable.all (Definable.all
    ((Definable.subset (N := N) (n := d+4) (i := 3) (j := l+4) (by omega) (by omega)).implies
      ((Definable.orderType (N := N) (R := fun _ => N.mem) Definable.membership_relation
        (n := d+4) (i := 3) (j := 3) (k := i+4) (by omega) (by omega) (by omega)).implies
        ((Definable.subset (N := N) (n := d+4) (i := 2) (j := l+4) (by omega) (by omega)).implies
          ((Definable.orderType (N := N) (R := fun _ => N.mem) Definable.membership_relation
            (n := d+4) (i := 2) (j := 2) (k := i+4) (by omega) (by omega) (by omega)).implies
            ((Definable.graphValue (N := N) (n := d+4) (i := k+4) (j := 3) (k := 1)
              (by omega) (by omega) (by omega)).implies
              ((Definable.mem (N := N) (n := d+4) (i := 1) (j := j+4) (by omega) (by omega)).implies
                ((Definable.graphValue (N := N) (n := d+4) (i := k+4) (j := 2) (k := 0)
                  (by omega) (by omega) (by omega)).implies
                  ((Definable.mem (N := N) (n := d+4) (i := 0) (j := j+4) (by omega) (by omega)).implies
                    (Definable.eq (n := d+4) (i := 1) (j := 0) (by omega) (by omega)))))))))))))

theorem admittedHomogeneity_def (q : A) {d i j k l : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) (hl : l < d) :
    N.square.Definable d (fun env => N.AdmittedHomogeneity q (env i) (env j) (env k) (env l)) :=
  Definable.all (Definable.all (Definable.all (Definable.all
    ((Definable.subset (N := N) (n := d+4) (i := 3) (j := l+4) (by omega) (by omega)).implies
      ((Definable.orderType (N := N) (R := fun _ => N.mem) Definable.membership_relation
        (n := d+4) (i := 3) (j := 3) (k := i+4) (by omega) (by omega) (by omega)).implies
        ((Definable.subset (N := N) (n := d+4) (i := 2) (j := l+4) (by omega) (by omega)).implies
          ((Definable.orderType (N := N) (R := fun _ => N.mem) Definable.membership_relation
            (n := d+4) (i := 2) (j := 2) (k := i+4) (by omega) (by omega) (by omega)).implies
            ((Definable.graphValue (N := N) (n := d+4) (i := k+4) (j := 3) (k := 1)
              (by omega) (by omega) (by omega)).implies
              ((Definable.graphValue (N := N) (n := d+4) (i := k+4) (j := 2) (k := 0)
                (by omega) (by omega) (by omega)).implies
                (Definable.all ((Definable.atom (S := N.square) q (n := d+5) (i := j+5) (j := 0)
                  (by omega) (by omega)).implies
                    ((Definable.mem (N := N) (n := d+5) (i := 0) (j := 2) (by omega) (by omega)).iff
                      (Definable.mem (N := N) (n := d+5) (i := 0) (j := 1) (by omega) (by omega))))))))))))))

theorem nonzeroOrdinal_def {d i : Nat} (hi : i < d) :
    N.square.Definable d (fun env => Ordinal N.mem (env i) ∧ env i ≠ N.empty) := by
  apply ((Definable.ordinal (N := N) hi).and (Definable.empty (N := N) hi).not).congr
  intro env
  exact and_congr Iff.rfl (not_congr (N.empty_unique _))

theorem longHostedSamples_inter_def (host : A) {d i j k : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) :
    N.square.Definable d (fun env => N.LongHostedSamples host (env i) (N.inter (env j) (env k))) := by
  have meaning := Definable.ex
    ((Definable.intersection (N := N) (n := d+1) (i := j+1) (j := k+1) (k := 0)
      (by omega) (by omega) (by omega)).and
        (N.longHostedSamples_def host (d := d+1) (i := i+1) (j := 0) (by omega) (by omega)))
  apply meaning.congr
  intro env
  exact ⟨fun ⟨_,same,holds⟩ => same ▸ holds,fun holds => ⟨_,rfl,holds⟩⟩

theorem preparationWitness_def (host q : A) {d iw inum ip idelta ifn it is₁ is₂ iu : Nat}
    (hw : iw < d) (hn : inum < d) (hp : ip < d) (hd : idelta < d) (hf : ifn < d)
    (ht : it < d) (hs₁ : is₁ < d) (hs₂ : is₂ < d) (hu : iu < d) :
    N.square.Definable d (fun env => N.PreparationWitness host q (env iw) (env inum) (env ip)
      (env idelta) (env ifn) (env it) (env is₁) (env is₂) (env iu)) :=
  (Definable.subset (N := N) hs₁ hd).and
    ((Definable.boundedAll hs₁ _ (N.nonzeroOrdinal_def (d := d+1) (i := 0) (by omega))).and
      ((Definable.mem (N := N) hu hs₁).and
        ((N.longHostedSamples_inter_def host hw hs₁ hu).and
          ((N.finiteHomogeneity_def hn hp hf hs₁).and
            ((Definable.boundedAll hs₂ _
              ((Definable.mem (N := N) (n := d+1) (i := 0) (j := is₁+1) (by omega) (by omega)).and
                (Definable.mem (N := N) (n := d+1) (i := iu+1) (j := 0) (by omega) (by omega)))).and
                  ((N.longHostedSamples_def host hw hs₂).and
                    (N.admittedHomogeneity_def q hn hu ht hs₂)))))))

theorem goodPreparation_def (host q : A) {d iw inum ip idelta ifn it : Nat}
    (hw : iw < d) (hn : inum < d) (hp : ip < d) (hd : idelta < d) (hf : ifn < d) (ht : it < d) :
    N.square.Definable d (fun env => N.GoodPreparation host q (env iw) (env inum) (env ip)
      (env idelta) (env ifn) (env it)) :=
  Definable.ex (Definable.ex (Definable.ex
    (N.preparationWitness_def host q (d := d+3) (iw := iw+3) (inum := inum+3) (ip := ip+3)
      (idelta := idelta+3) (ifn := ifn+3) (it := it+3) (is₁ := 2) (is₂ := 1) (iu := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))))

end OpenTuring.SquareRepresentation.SquareContext
