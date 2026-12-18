import Balance16

/- Group counts through a point or pair and their capacities. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def groupCount (D : Fam) (g : Row → ℕ) (i : ℕ) : ℕ := (D.filter (fun T => g T = i)).card
def tag (I P T : Row) : ℕ := colour I (T \ P)
def nearCount (D : Fam) (I P : Row) := groupCount (supers D P) (tag I P)

theorem by_groups {g : Row → ℕ} (h : ∀ T ∈ D, g T ≤ k) (f : ℕ → ℤ) :
    (∑ T ∈ D, f (g T)) = ∑ i ∈ range (k+1), (groupCount D g i : ℤ)*f i := by
  rw [fibres D g k h]
  refine sum_congr rfl ?_
  intro i _
  simp only [groupCount,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun _ t => by rw [(mem_filter.mp t).2]

theorem sum_groupCount {g : Row → ℕ} (h : ∀ T ∈ D, g T ≤ k) :
    (∑ i ∈ range (k+1), groupCount D g i) = D.card := by
  have v := by_groups h (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at v
  exact_mod_cast v.symm

def orderedPairs (d : ℕ → ℕ) (i j : ℕ) : ℤ :=
  (d i:ℤ)*d j - if i=j then (d i:ℤ) else 0

theorem ordered_groups {g : Row → ℕ} (h : ∀ T ∈ D, g T ≤ k) (f : ℕ → ℕ → ℤ) :
    (∑ T ∈ D, ∑ Q ∈ D, off T Q * f (g T) (g Q)) =
     ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), orderedPairs (groupCount D g) i j*f i j := by
  have eq (T) (t : T ∈ D) :
      (∑ Q ∈ D, off T Q * f (g T) (g Q)) =
      (∑ j ∈ range (k+1), (groupCount D g j:ℤ)*f (g T) j) - f (g T) (g T) := by
    simp only [off,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,
      sum_ite_eq,t,if_true]
    rw [by_groups h (f (g T))]
  rw [sum_congr rfl eq,by_groups h (fun i =>
    (∑ j ∈ range (k+1), (groupCount D g j:ℤ)*f i j) - f i i)]
  refine sum_congr rfl ?_
  intro i u
  simp only [orderedPairs,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,u,if_true,
    mul_sub,mul_sum,mul_assoc]

theorem tag_range (s : Uniform 3 D) (I P : Row) :
    ∀ T ∈ supers D P, tag I P T ≤ 3-P.card := by
  intro T a
  obtain ⟨t,p⟩ := over.mp a
  exact (colour_le _ _).trans (by rw [card_sdiff_of_subset p,s _ t])

theorem near_cap (s : Uniform 3 D) (I P : Row) (b : l ≤ 3-P.card) :
    nearCount D I P l ≤ ((16-I.card)-(P.card-colour I P)).choose (3-P.card-l) *
                        (I.card-colour I P).choose l := by
  rw [←(outside I P).1,←(outside I P).2,←fibre_size (univ \ P) I b]
  apply card_le_card_of_injOn (fun T => T \ P)
  · intro T t
    obtain ⟨u,v⟩ := mem_filter.mp t
    obtain ⟨h,p⟩ := over.mp u
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),by rw [card_sdiff_of_subset p,s _ h]⟩,v⟩
  · intro T t Y y e
    simpa only [union_sdiff_of_subset (over.mp (mem_filter.mp t).1).2,
      union_sdiff_of_subset (over.mp (mem_filter.mp y).1).2] using congrArg (P ∪ ·) e

theorem vertex_degree (h : G.IsUniform 3) (v : Pt) :
    (supers (holes G) {v}).card + (Link v G).card = 105 := by
  have e : supers (holes G) {v} = supers (layer Pt 3) {v} \ supers G {v} := by
    ext T
    simp only [over,holes,mem_sdiff]
    tauto
  have b : supers G {v} ⊆ supers (layer Pt 3) {v} :=
    fun _ t => over.mpr ⟨insideG h (over.mp t).1,(over.mp t).2⟩
  have z : (Link v G).card = (supers G {v}).card := by
    rw [←Fifteen.point_count]
    simp [supers,singleton_subset_iff]
  rw [e,z,card_sdiff_add_card_eq_card b,supers16 (card_singleton v) (by decide)]
  decide


end Order16

end Sauer.Links
