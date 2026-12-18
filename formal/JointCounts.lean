import Scoring

/- Ordered pairs of incidences, read up and down the Boolean lattice. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}

theorem up_both (D B F : Fam) (g : Row → Row → Row → ℤ) :
    (∑ U ∈ F, ∑ T ∈ subrows D U, ∑ P ∈ subrows B U, g T P U) =
      ∑ T ∈ D, ∑ P ∈ B, ∑ U ∈ supers F (T ∪ P), g T P U := by
  rw [weighted D F (fun T U => ∑ P ∈ subrows B U, g T P U)]
  refine sum_congr rfl ?_
  intro T _
  rw [weighted B (supers F T) (fun P U => g T P U)]
  apply sum_congr rfl
  intro P _
  have e : supers (supers F T) P = supers F (T ∪ P) := by
    ext A
    simp only [over,union_subset_iff,and_assoc]
  rw [e]

theorem down_both (D B F : Fam) (g : Row → Row → Row → ℤ) :
    (∑ U ∈ F, ∑ T ∈ supers D U, ∑ P ∈ supers B U, g T P U) =
      ∑ T ∈ D, ∑ P ∈ B, ∑ U ∈ subrows F (T ∩ P), g T P U := by
  rw [←weighted F D (fun U T => ∑ P ∈ supers B U, g T P U)]
  refine sum_congr rfl ?_
  intro T _
  rw [←weighted (subrows F T) B (fun U P => g T P U)]
  apply sum_congr rfl
  intro P _
  have e : subrows (subrows F T) P = subrows F (T ∩ P) := by
    ext A
    simp only [under,subset_inter_iff,and_assoc]
  rw [e]

theorem double_up (D B F : Fam) (g : Row → Row → ℤ) :
    (∑ U ∈ F, ∑ T ∈ subrows D U, ∑ P ∈ subrows B U, g T P) =
      ∑ T ∈ D, ∑ P ∈ B, ((supers F (T ∪ P)).card : ℤ)*g T P := by
  rw [up_both D B F (fun T P _ => g T P)]
  simp only [sum_const,nsmul_eq_mul]

theorem double_down (D B : Fam) (k : ℕ) (g : Row → Row → ℤ) :
    (∑ U ∈ layer Pt k, ∑ T ∈ supers D U, ∑ P ∈ supers B U, g T P) =
      ∑ T ∈ D, ∑ P ∈ B, ((T ∩ P).card.choose k : ℤ)*g T P := by
  rw [down_both D B (layer Pt k) (fun T P _ => g T P)]
  simp only [sum_const,nsmul_eq_mul,all_sub,card_powersetCard]

theorem empty_above (big : k < A.card) : supers (layer Pt k) A = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro U t
  obtain ⟨y,z⟩ := over.mp t
  exact big.not_ge ((card_le_card z).trans (on_layer.mp y).le)

theorem one_above (eq : A.card = k) : (supers (layer Pt k) A).card = 1 := by
  rw [supers16 eq (le_refl _),Nat.sub_self,Nat.choose_zero_right]

theorem incidence_product (B D F : Fam) :
    (∑ U ∈ F, ((subrows B U).card : ℤ) * (subrows D U).card) =
      ∑ A ∈ B, ∑ T ∈ D, ((supers F (A ∪ T)).card : ℤ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using double_up B D F (fun _ _ => 1)

theorem nest (A : Row) (T : Row) (k l : ℕ) (s : T ⊆ A) (t : T.card = k)
    (v : k ≤ l) : (supers (A.powersetCard l) T).card = (A.card-k).choose (l-k) := by
  let W := (A \ T).powersetCard (l-k)
  have he : supers (A.powersetCard l) T = W.image (fun U => T ∪ U) := by
    ext U
    constructor
    · intro u
      obtain ⟨a,p⟩ := over.mp u
      obtain ⟨q,c⟩ := mem_powersetCard.mp a
      refine mem_image.mpr ⟨U \ T,mem_powersetCard.mpr ⟨sdiff_subset_sdiff q (Subset.refl _),?_⟩,?_⟩
      · rw [card_sdiff_of_subset p,c,t]
      · exact union_sdiff_of_subset p
    · intro i
      obtain ⟨X,x,rfl⟩ := mem_image.mp i
      obtain ⟨p,q⟩ := mem_powersetCard.mp x
      have d : Disjoint T X := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (p b)).2 a
      refine over.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset s (p.trans sdiff_subset),?_⟩,subset_union_left⟩
      rw [card_union_of_disjoint d,t,q]
      omega
  have inv (X) (x : X ∈ W) : (T ∪ X) \ T = X := by
    have e := (mem_powersetCard.mp x).1
    ext z
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun b => ⟨Or.inr b,(mem_sdiff.mp (e b)).2⟩⟩
  have inj : Set.InjOn (fun X => T ∪ X) (↑W : Set Row) := by
    intro X a Y b p
    exact (inv X a).symm.trans ((congrArg (· \ T) p).trans (inv Y b))
  rw [he,card_image_of_injOn inj]
  simp [W,card_powersetCard,card_sdiff_of_subset s,t]

end Order16

end Sauer.Links
