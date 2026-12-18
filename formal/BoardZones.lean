import FiveBits

/- Permutations respecting the five points and the marked class. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


abbrev Relab := Equiv.Perm Pt
def zone (I U : Row) (x : Pt) : Bool × Bool := (decide (x ∈ I),decide (x ∈ U))

theorem same_zone_sizes {J V : Row} (a : I.card = J.card) (b : U.card = V.card)
    (c : colour I U = colour J V) (q : Bool × Bool) :
    Fintype.card {x // zone I U x = q} = Fintype.card {x // zone J V x = q} := by
  rw [Fintype.card_subtype,Fintype.card_subtype]
  rcases q with ⟨i,u⟩
  cases i <;> cases u
  · have h (A B : Row) : (univ.filter (fun x => zone A B x = (false,false))) =
        (univ \ B) \ A := by ext x; simp [zone]; tauto
    rw [h,h,(outside I U).2,(outside J V).2,a,b,c]
  · have h (A B : Row) : (univ.filter (fun x => zone A B x = (false,true))) = B \ A :=
      by ext x; simp [zone]; tauto
    rw [h,h]
    have := colour_count I U
    have := colour_count J V
    omega
  · have h (A B : Row) : (univ.filter (fun x => zone A B x = (true,false))) =
        (univ \ B) ∩ A := by ext x; simp [zone]; tauto
    rw [h,h,(outside I U).1,(outside J V).1,a,c]
  · have h (A B : Row) : (univ.filter (fun x => zone A B x = (true,true))) = B ∩ A :=
      by ext x; simp [zone]; tauto
    rw [h,h]
    exact c

theorem same_labels {J V : Row} (a : I.card = J.card) (b : U.card = V.card)
    (c : colour I U = colour J V) : ∃ e : Relab, I.image e = J ∧ U.image e = V := by
  let m := fun q => Fintype.equivOfCardEq (same_zone_sizes a b c q)
  let e : Relab := (Equiv.sigmaFiberEquiv (zone I U)).symm.trans
      ((Equiv.sigmaCongrRight m).trans (Equiv.sigmaFiberEquiv (zone J V)))
  have eq (x : Pt) : zone J V (e x) = zone I U x :=
    (m (zone I U x) ⟨x,rfl⟩).property
  have lab (x : Pt) : (e x ∈ J ↔ x ∈ I) ∧ (e x ∈ V ↔ x ∈ U) := by
    have h := eq x
    simp only [zone,Prod.mk.injEq,decide_eq_decide] at h
    exact h
  refine ⟨e,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [mem_image,e.injective.eq_iff,exists_eq_right]
    exact (lab x).1.symm
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [mem_image,e.injective.eq_iff,exists_eq_right]
    exact (lab x).2.symm


end Order16

end Sauer.Links
