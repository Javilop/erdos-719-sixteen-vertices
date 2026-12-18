import TwinCounts

/- Double counting a tetrahedron together with a missing triple. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}

theorem hole_block (a : A ∈ tet G) (d : T ∈ holes G) :
    (supers (layer Pt 5) (A ∪ T)).card = (A ∩ T).card.choose 2 := by
  have t := sz_holes G _ d
  have z := sz_tet G _ a
  have c := card_union_add_card_inter A T
  have h : (A ∩ T).card < 3 := by
    by_contra! p
    have e : A ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact no_hole a d (e ▸ inter_subset_left)
  by_cases q : (A ∩ T).card = 2
  · rw [one_above (show (A ∪ T).card = 5 by omega),q,Nat.choose_self]
  rw [empty_above (by omega : 5 < (A ∪ T).card),card_empty,Nat.choose_eq_zero_of_lt (by omega)]

theorem sub_level (A T : Row) (k : ℕ) :
    subrows (A.powersetCard k) T = (A ∩ T).powersetCard k := by
  ext X
  simp only [under,mem_powersetCard,subset_inter_iff]
  tauto

theorem loss_total (D : Fam) (T : Row) :
    loss D T = ∑ Y ∈ D, (T ∩ Y).card.choose 2 := by
  unfold loss deg2
  rw [incidence]
  simp_rw [sub_level,card_powersetCard]

theorem meet_count (G : Fam) :
    (∑ U ∈ layer Pt 5, ((subrows (tet G) U).card : ℤ) * (subrows (holes G) U).card) =
      ∑ A ∈ tet G, (loss (holes G) A : ℤ) := by
  rw [incidence_product]
  apply sum_congr rfl
  intro A a
  rw [loss_total,Nat.cast_sum]
  exact sum_congr rfl fun _ d => congrArg Nat.cast (hole_block a d)

theorem loss_all_faces (D : Fam) (a : A.card = 4) :
    (∑ T ∈ A.powersetCard 3, loss D T) = 2 * loss D A := by
  have h (T) (t : T ∈ A.powersetCard 3) :
      loss D T = ∑ P ∈ subrows (A.powersetCard 2) T, deg2 D P := by
    rw [sub_level,inter_eq_right.mpr (mem_powersetCard.mp t).1]
    rfl
  rw [sum_congr rfl h]
  have z := weighted_const (A.powersetCard 2) (A.powersetCard 3)
    (fun P => (deg2 D P : ℤ))
  have g : (∑ T ∈ A.powersetCard 3, ∑ P ∈ subrows (A.powersetCard 2) T, deg2 D P) =
      ∑ P ∈ A.powersetCard 2, (supers (A.powersetCard 3) P).card * deg2 D P := by
    exact_mod_cast z
  rw [g,loss,mul_sum]
  refine sum_congr rfl ?_
  intro P p
  obtain ⟨x,y⟩ := mem_powersetCard.mp p
  rw [nest _ _ _ _ x y (by decide),a,show (4-2:ℕ).choose (3-2) = 2 by decide]

theorem cross_sum (h : G.IsUniform 3) :
    (∑ U ∈ layer Pt 5, 2 * (((subrows (tet G) U).card : ℤ) * (subrows (holes G) U).card)) =
      ∑ T ∈ G, (valence (tet G) T : ℤ)*loss (holes G) T := by
  rw [←mul_sum,meet_count,←face_sum h (fun T => (loss (holes G) T : ℤ)),mul_sum]
  refine sum_congr rfl ?_
  intro A a
  exact_mod_cast (loss_all_faces (holes G) (sz_tet G _ a)).symm

end Order16

end Sauer.Links
