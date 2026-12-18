import Profiles16

/- Transferring marked vertex counts and pairs of holes to the five-set layer. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def starRatio (T Q : Row) : ℤ := if (T ∩ Q).card = 1 then 12 else 1

def fanEntry (I : Row) (f : ℕ → ℕ → ℕ → ℤ) (T Q P : Row) : ℤ :=
  off T Q * f (colour I P) (tag I P T) (tag I P Q)

def fan (I : Row) (f : ℕ → ℕ → ℕ → ℤ) (T Q : Row) : ℤ :=
  ∑ P ∈ (T ∩ Q).powersetCard 1, fanEntry I f T Q P

def fans (I : Row) (f : ℕ → ℕ → ℕ → ℤ) (B : Fam) : ℤ :=
  ∑ T ∈ B, ∑ Q ∈ B, starRatio T Q * fan I f T Q

def arms (I : Row) (g : ℕ → ℕ → ℤ) (B : Fam) : ℤ :=
  ∑ T ∈ B, ∑ P ∈ T.powersetCard 1, g (colour I P) (tag I P T)

theorem star_factor (t : T.card = 3) (q : Q.card = 3) (I : Row)
    (f : ℕ → ℕ → ℕ → ℤ) :
    ((supers (layer Pt 5) (T ∪ Q)).card : ℤ)*(starRatio T Q * fan I f T Q) =
       12 * fan I f T Q := by
  by_cases e : T = Q
  · simp [e,fan,fanEntry,off]
  have h : (T ∩ Q).card < 3 := by
    by_contra! less
    have d : T ∩ Q = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact e (eq_of_subset_of_card_le (show T ⊆ Q from d ▸ inter_subset_right) (by omega))
  have b := card_union_add_card_inter T Q
  by_cases o : (T ∩ Q).card = 1
  · rw [one_above (by omega : (T ∪ Q).card = 5),starRatio,if_pos o,Nat.cast_one,one_mul]
  by_cases m : (T ∩ Q).card = 2
  · rw [supers16 (by omega : (T ∪ Q).card = 4) (by decide),starRatio,if_neg o,one_mul,
        show ((16-4:ℕ).choose (5-4) : ℤ) = 12 by decide]
  have n : (T ∩ Q).powersetCard 1 = ∅ :=
    card_eq_zero.mp (by rw [card_powersetCard,Nat.choose_one_right]; omega)
  simp [fan,n]

theorem stars_transfer (s : Uniform 3 D) (I : Row) (f : ℕ → ℕ → ℕ → ℤ) :
    (∑ U ∈ layer Pt 5, fans I f (subrows D U)) =
      12 * ∑ P ∈ layer Pt 1, ∑ T ∈ supers D P,
           ∑ Q ∈ supers D P, fanEntry I f T Q P := by
  unfold fans
  rw [double_up D D _ (fun T Q => starRatio T Q * fan I f T Q),
    down_both D D _ (fanEntry I f),mul_sum]
  refine sum_congr rfl ?_
  intro T t
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro Q q
  rw [all_sub,star_factor (s _ t) (s _ q)]
  rfl

theorem arms_transfer (s : Uniform 3 D) (I : Row) (g : ℕ → ℕ → ℤ) :
    (∑ U ∈ layer Pt 5, arms I g (subrows D U)) =
      78 * ∑ P ∈ layer Pt 1, ∑ T ∈ supers D P, g (colour I P) (tag I P T) := by
  unfold arms
  rw [weighted_all s (show 3 ≤ 5 by decide)
    (fun T => ∑ P ∈ T.powersetCard 1, g (colour I P) (tag I P T)),
    weighted_on D 1 (fun P T => g (colour I P) (tag I P T)),
    show ((16-3:ℕ).choose (5-3) : ℤ) = 78 by decide]

def spokes (g : ℕ → ℤ) (d : ℕ → ℕ) : ℤ :=
  ∑ i ∈ range 3, (d i:ℤ)*g i

def wedges (f : ℕ → ℕ → ℤ) (d : ℕ → ℕ) : ℤ :=
  ∑ i ∈ range 3, ∑ j ∈ range 3, orderedPairs d i j * f i j

theorem spokes_total (s : Uniform 3 D) (I : Row) (g : ℕ → ℕ → ℤ) :
    (∑ U ∈ layer Pt 5, arms I g (subrows D U)) =
     78 * ∑ x : Pt, spokes (g (mark I x)) (nearCount D I {x}) := by
  rw [arms_transfer s,show layer Pt 1 = univ.powersetCard 1 from rfl, single_sum]
  congr 1
  refine sum_congr rfl ?_
  intro x _
  rw [by_groups (tag_range s I {x}) (g _),card_singleton]
  rfl

theorem wedges_total (s : Uniform 3 D) (I : Row) (f : ℕ → ℕ → ℕ → ℤ) :
    (∑ U ∈ layer Pt 5, fans I f (subrows D U)) =
      12 * ∑ x : Pt, wedges (f (mark I x)) (nearCount D I {x}) := by
  rw [stars_transfer s,show layer Pt 1 = univ.powersetCard 1 from rfl,single_sum]
  congr 1
  refine sum_congr rfl ?_
  intro x _
  unfold fanEntry
  rw [ordered_groups (tag_range s I {x}) (f _),card_singleton]
  rfl


end Order16

end Sauer.Links
