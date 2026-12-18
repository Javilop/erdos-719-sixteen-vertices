import Spread16

/- Splitting a layer at a prescribed subset. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def colour (I V : Row) : ℕ := (V ∩ I).card
def mark (I : Row) (x : Pt) : ℕ := colour I {x}

theorem colour_le (I V : Row) : colour I V ≤ V.card := card_le_card inter_subset_left
theorem colour_size (I V : Row) : colour I V ≤ I.card := card_le_card inter_subset_right

theorem colour_count (I V : Row) : (V \ I).card + colour I V = V.card := by
  rw [colour,card_sdiff_add_card_inter]

theorem cut_parts (hx : P ⊆ A \ I) (hy : Q ⊆ A ∩ I) :
    (P ∪ Q) \ I = P ∧ (P ∪ Q) ∩ I = Q ∧ Disjoint P Q ∧ P ∪ Q ⊆ A := by
  have n {x} (e : x ∈ P) := (mem_sdiff.mp (hx e)).2
  have y {x} (e : x ∈ Q) := (mem_inter.mp (hy e)).2
  refine ⟨?_,?_,disjoint_left.mpr fun _ p q => n p (y q),
    union_subset (hx.trans sdiff_subset) (hy.trans inter_subset_left)⟩
  · ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right fun i => h.2 (y i),fun h => ⟨Or.inl h,n h⟩⟩
  · ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left fun i => n i h.2,fun h => ⟨Or.inr h,y h⟩⟩

theorem fibres (D : Fam) (g : Row → ℕ) (k : ℕ) (h : ∀ V ∈ D, g V ≤ k) (f : Row → ℤ) :
    (∑ V ∈ D, f V) = ∑ j ∈ range (k+1), ∑ V ∈ D with g V = j, f V := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro V v
  have t : g V ∈ range (k+1) := mem_range.mpr (Nat.lt_succ_of_le (h _ v))
  simp [t]

theorem split_part (S I : Row) (hk : l ≤ k) (f : Row → ℤ) :
    (∑ V ∈ S.powersetCard k with colour I V = l, f V) =
     ∑ X ∈ (S \ I).powersetCard (k-l), ∑ Y ∈ (S ∩ I).powersetCard l, f (X ∪ Y) := by
  symm
  rw [←sum_product']
  apply sum_bij' (fun p _ => p.1 ∪ p.2) (fun V _ => (V \ I,V ∩ I))
  · rintro ⟨X,Y⟩ p
    obtain ⟨a,b⟩ := mem_product.mp p
    obtain ⟨c,d⟩ := mem_powersetCard.mp a
    obtain ⟨e,g⟩ := mem_powersetCard.mp b
    obtain ⟨_,q,o,r⟩ := cut_parts c e
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨r,?_⟩,?_⟩
    · rw [card_union_of_disjoint o,d,g,Nat.sub_add_cancel hk]
    · rw [colour,q,g]
  · intro V v
    obtain ⟨p,q⟩ := mem_filter.mp v
    obtain ⟨s,t⟩ := mem_powersetCard.mp p
    have := colour_count I V
    apply mem_product.mpr
    exact ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff s (Subset.refl _),by dsimp; omega⟩,
      mem_powersetCard.mpr ⟨inter_subset_inter s (Subset.refl _),q⟩⟩
  · rintro ⟨X,Y⟩ p
    obtain ⟨a,b⟩ := mem_product.mp p
    obtain ⟨q,r,_⟩ := cut_parts (mem_powersetCard.mp a).1 (mem_powersetCard.mp b).1
    exact Prod.ext q r
  · intro V _
    exact sdiff_union_inter V I
  · intros; rfl

theorem split_sum (S I : Row) (k : ℕ) (f : Row → ℤ) :
    (∑ V ∈ S.powersetCard k, f V) =
      ∑ l ∈ range (k+1), ∑ X ∈ (S \ I).powersetCard (k-l),
        ∑ Y ∈ (S ∩ I).powersetCard l, f (X ∪ Y) := by
  rw [fibres _ (colour I) k (fun V v => (colour_le _ _).trans (mem_powersetCard.mp v).2.le)]
  exact sum_congr rfl fun _ h => split_part S I (Nat.le_of_lt_succ (mem_range.mp h)) f

theorem fibre_size (S I : Row) (h : l ≤ k) :
    ((S.powersetCard k).filter (fun V => colour I V = l)).card =
       (S \ I).card.choose (k-l) * (S ∩ I).card.choose l := by
  have := split_part S I h (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard] at this
  exact_mod_cast this


end Order16

end Sauer.Links
