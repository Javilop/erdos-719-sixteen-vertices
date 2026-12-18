import Colours16

/- Layer minima and weighted counts for extensions. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def amount (I : Row) (k l : ℕ) : ℕ :=
  (16-I.card).choose (k-l) * I.card.choose l

theorem unmarked_count (I : Row) : (univ \ I).card = 16 - I.card := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem outside (I P : Row) :
    ((univ \ P) ∩ I).card = I.card - colour I P ∧
    ((univ \ P) \ I).card = (16-I.card) - (P.card - colour I P) := by
  have a : (univ \ P) ∩ I = I \ (P ∩ I) := by ext x; simp; tauto
  have b : (univ \ P) \ I = (univ \ I) \ (P \ I) := by ext x; simp; tauto
  have sub : P \ I ⊆ univ \ I := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  rw [a,b,card_sdiff_of_subset inter_subset_right,card_sdiff_of_subset sub,unmarked_count]
  exact ⟨rfl,by have := colour_count I P; omega⟩

theorem shade_add (e : Disjoint T V) (I : Row) :
    colour I (T ∪ V) = colour I T + colour I V := by
  unfold colour
  rw [union_inter_distrib_right,card_union_of_disjoint
    (Disjoint.mono inter_subset_left inter_subset_left e)]

theorem colour_point {v : Pt} : mark I v = if v ∈ I then 1 else 0 := by
  unfold mark colour
  split
  next b => rw [inter_eq_left.mpr (singleton_subset_iff.mpr b),card_singleton]
  next b =>
    apply card_eq_zero.mpr
    ext x
    simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl,h⟩
    contradiction

theorem choose_sum (S I : Row) (k : ℕ) (g : ℕ → ℤ) :
    (∑ T ∈ S.powersetCard k, g (colour I T)) =
    ∑ i ∈ range (k+1), ((S ∩ I).card.choose i : ℤ) *
      (S \ I).card.choose (k-i) * g i := by
  rw [fibres _ (colour I) k (fun V v => (colour_le _ _).trans (mem_powersetCard.mp v).2.le)]
  refine sum_congr rfl ?_
  intro i h
  have le := Nat.le_of_lt_succ (mem_range.mp h)
  calc
    _ = ∑ _T ∈ S.powersetCard k with colour I _T = i, g i := by
      exact sum_congr rfl fun T t => by rw [(mem_filter.mp t).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,fibre_size S I le,Nat.cast_mul]
      ring

theorem lower_layer (I : Row) (k : ℕ) (f : Row → ℤ) (g : ℕ → ℤ)
    (law : ∀ T ∈ layer Pt k, g (colour I T) ≤ f T) :
    (∑ i ∈ range (k+1), (amount I k i : ℤ)*g i) ≤ ∑ T ∈ layer Pt k, f T := by
  have v := sum_le_sum law
  unfold layer at v
  rw [choose_sum] at v
  simp only [amount,unmarked_count,univ_inter,Nat.cast_mul] at *
  simp only [mul_comm (Nat.cast (Nat.choose (16-I.card) _) : ℤ) _]
  exact v

theorem extensions_sum (P : Row) (s : P.card = k) (v : k ≤ l) (f : Row → ℤ) :
    (∑ X ∈ supers (layer Pt l) P, f X) = ∑ Y ∈ (univ \ P).powersetCard (l-k), f (P ∪ Y) := by
  symm
  apply sum_bij' (fun Y _ => P ∪ Y) (fun X _ => X \ P)
  · intro Y y
    obtain ⟨a,b⟩ := mem_powersetCard.mp y
    have d : Disjoint P Y := disjoint_left.mpr fun _ p q => (mem_sdiff.mp (a q)).2 p
    exact over.mpr ⟨on_layer.mpr (by rw [card_union_of_disjoint d,b,s]; omega),subset_union_left⟩
  · intro X x
    obtain ⟨a,b⟩ := over.mp x
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
      by rw [card_sdiff_of_subset b,on_layer.mp a,s]⟩
  · intro Y y
    have q := (mem_powersetCard.mp y).1
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun b => ⟨Or.inr b,(mem_sdiff.mp (q b)).2⟩⟩
  · intro X x
    exact union_sdiff_of_subset (over.mp x).2
  · intros; rfl


end Order16

end Sauer.Links
