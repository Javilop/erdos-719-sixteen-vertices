import CrossCounts

/- The exact second moment of missing pair sums. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem single_sum (S : Row) (f : Row → ℤ) :
    (∑ V ∈ S.powersetCard 1, f V) = ∑ x ∈ S, f {x} := by
  symm
  apply sum_bij (fun x _ => {x})
  · intro x h
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr h,card_singleton _⟩
  · intro x _ y _ e
    simpa using e
  · intro V t
    obtain ⟨a,b⟩ := mem_powersetCard.mp t
    obtain ⟨x,rfl⟩ := card_eq_one.mp b
    exact ⟨x,singleton_subset_iff.mp a,rfl⟩
  · intros; rfl

theorem point_pairs (s : Uniform 3 D) (v : Pt) :
    (∑ P ∈ supers (layer Pt 2) {v}, deg2 D P) = 2 * (supers D {v}).card := by
  unfold deg2
  rw [incidence]
  have h (T) (t : T ∈ D) :
      (subrows (supers (layer Pt 2) {v}) T).card = if {v} ⊆ T then 2 else 0 := by
    have e : subrows (supers (layer Pt 2) {v}) T = supers (T.powersetCard 2) {v} := by
      ext P
      simp only [under,over,on_layer,mem_powersetCard]
      tauto
    rw [e]
    split
    next a =>
      rw [nest T _ _ _ a (card_singleton v) (by decide),s _ t]
      decide
    next a =>
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ u =>
        a ((over.mp u).2.trans (mem_powersetCard.mp (over.mp u).1).1))
  rw [sum_congr rfl h,←sum_filter,sum_const,smul_eq_mul,mul_comm]
  rfl

theorem common3 (a : P.card = 2) (b : Q.card = 2) :
    ((supers (layer Pt 3) (P ∪ Q)).card : ℤ) =
     (if P = Q then 12 else 0) + ((P ∩ Q).card.choose 1:ℤ) := by
  by_cases e : P = Q
  · subst Q
    rw [union_idempotent,inter_self,supers16 a (by decide),a,if_pos rfl]
    decide
  rw [if_neg e,zero_add,Nat.choose_one_right]
  have h : (P ∩ Q).card < 2 := by
    by_contra! less
    have d : P ∩ Q = P := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact e (eq_of_subset_of_card_le (show P ⊆ Q from d ▸ inter_subset_right) (by omega))
  have c := card_union_add_card_inter P Q
  by_cases m : (P ∩ Q).card = 1
  · rw [one_above (show (P ∪ Q).card = 3 by omega),m]
  rw [empty_above (show 3 < (P ∪ Q).card by omega),card_empty,show (P ∩ Q).card = 0 by omega]

theorem square_sum (D : Fam) (f : Row → ℕ) :
    (∑ T ∈ D, ∑ P ∈ D, (f T:ℤ)*f P) = ((∑ T ∈ D, f T : ℕ):ℤ)^2 := by
  rw [sq,Nat.cast_sum,sum_mul_sum]

theorem square_loss (s : Uniform 3 D) :
    (∑ T ∈ layer Pt 3, (loss D T : ℤ)^2) =
     12*(∑ P ∈ layer Pt 2, (deg2 D P : ℤ)^2) +
      4*(∑ v : Pt, ((supers D {v}).card : ℤ)^2) := by
  let W := layer Pt 2
  let f := fun P Q => (deg2 D P : ℤ) * deg2 D Q
  have a := double_up W W (layer Pt 3) f
  have b := double_down W W 1 f
  simp only [W,f,all_sub,square_sum] at a b
  rw [show (layer Pt 1) = univ.powersetCard 1 from rfl, single_sum] at b
  simp_rw [point_pairs s] at b
  have j : (∑ v : Pt, ((2 * (supers D {v}).card : ℕ) : ℤ)^2) =
      4*(∑ v : Pt, ((supers D {v}).card : ℤ)^2) := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by push_cast; ring
  rw [j] at b
  unfold loss
  rw [a,b,mul_sum,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro P p
  have e (Q) (q : Q ∈ layer Pt 2) := common3 (on_layer.mp p) (on_layer.mp q)
  have replace (Q) (q : Q ∈ layer Pt 2) :
      ((supers (layer Pt 3) (P ∪ Q)).card:ℤ)*((deg2 D P:ℤ)*deg2 D Q) =
       (if P = Q then 12*((deg2 D P:ℤ)*deg2 D Q) else 0) +
       ((P ∩ Q).card.choose 1:ℤ)*((deg2 D P:ℤ)*deg2 D Q) := by
    rw [e Q q,add_mul,ite_mul,zero_mul]
  rw [sum_congr rfl replace]
  rw [sum_add_distrib]
  simp [p,sq]


end Order16

end Sauer.Links
