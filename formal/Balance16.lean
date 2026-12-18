import ColourSums

/- Cancellation under extending a four-set by one point. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem vertex_total (S I : Row) : (∑ x ∈ S, (mark I x:ℤ)) = ((S ∩ I).card:ℤ) := by
  have eq : S.filter (· ∈ I) = S ∩ I := by ext x; simp
  simp only [colour_point,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_boole,eq]

def stepFee (b j r : ℕ) : ℤ := ((b:ℤ)-r) - 12*((j:ℤ)-r)

theorem step_total (I : Row) (q : Q.card = 4) :
    (∑ U ∈ supers (layer Pt 5) Q, stepFee I.card (colour I U) (colour I Q)) = 0 := by
  rw [extensions_sum Q q (by decide : 4 ≤ 5)]
  change (∑ T ∈ (univ \ Q).powersetCard 1, stepFee I.card (colour I (Q ∪ T)) (colour I Q)) = 0
  rw [single_sum]
  have e (x) (p : x ∈ univ \ Q) :
      stepFee I.card (colour I (Q ∪ {x})) (colour I Q) =
        ((I.card:ℤ)-colour I Q) - 12*(mark I x:ℤ) := by
    have d : Disjoint Q {x} := disjoint_singleton_right.mpr (mem_sdiff.mp p).2
    rw [shade_add d, stepFee, Nat.cast_add, mark]; ring
  rw [sum_congr rfl e,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,
      vertex_total,unmarked_count,q,(outside I Q).1,Nat.cast_sub (colour_size I Q)]
  norm_num

def cons (I : Row) (D : Fam) (g : ℕ → ℕ → ℤ) (U : Row) :=
  ∑ Q ∈ U.powersetCard 4,
   stepFee I.card (colour I U) (colour I Q) * g (colour I Q) (subrows D Q).card

theorem cons_total (I : Row) (D : Fam) (g : ℕ → ℕ → ℤ) :
    (∑ U ∈ layer Pt 5, cons I D g U) = 0 := by
  unfold cons
  rw [weighted_on (layer Pt 5) 4 (fun Q U =>
    stepFee I.card (colour I U) (colour I Q) * g (colour I Q) (subrows D Q).card)]
  refine sum_eq_zero ?_
  intro Q q
  rw [←sum_mul,step_total I (on_layer.mp q),zero_mul]

theorem next_face (f : Row → ℤ) (u : U.card = k+1) :
    (∑ Q ∈ U.powersetCard k, f Q) = ∑ x ∈ U, f (U.erase x) := by
  symm
  apply sum_bij (fun x _ => U.erase x)
  · intro x h
    exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem h,u]; omega⟩
  · intro x a y _ e
    by_contra p
    have g : x ∈ U.erase y := mem_erase.mpr ⟨p,a⟩
    rw [←e] at g
    exact notMem_erase _ _ g
  · intro Q q
    obtain ⟨s,t⟩ := mem_powersetCard.mp q
    obtain ⟨x,n,e⟩ := step_up s (by rw [t,u])
    exact ⟨x,by rw [e]; simp,by rw [e,erase_insert n]⟩
  · intros; rfl


end Order16

end Sauer.Links
