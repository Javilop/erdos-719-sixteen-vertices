import StarSums

/- The two-colour hypergeometric coefficients for a pair of vertices. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def ends (D : Fam) (P : Row) : Row := (univ \ P).filter (fun x => insert x P ∈ D)
theorem in_ends : x ∈ ends D P ↔ x ∉ P ∧ insert x P ∈ D := by
  simp [ends]

theorem ends_eq (s : Uniform 3 D) (p : P.card = 2) :
    (ends D P).card = deg2 D P := by
  apply card_bij (fun x _ => insert x P)
  · intro x a
    exact over.mpr ⟨(in_ends.mp a).2,subset_insert _ _⟩
  · intro x a y _ e
    have d : x ∈ insert y P := by rw [←show insert x P = insert y P from e]; simp
    exact (mem_insert.mp d).resolve_right (in_ends.mp a).1
  · intro T t
    obtain ⟨a,b⟩ := over.mp t
    obtain ⟨x,n,e⟩ := step_up b (by rw [p,s _ a])
    exact ⟨x,in_ends.mpr ⟨n,e ▸ a⟩,e.symm⟩

theorem ends_restrict (P V : Row) (D : Fam) :
    ends (subrows D (P ∪ V)) P = V ∩ ends D P := by
  ext x
  simp only [in_ends,under,insert_subset_iff,mem_union,subset_union_left,and_true,mem_inter]
  tauto

theorem ends_sub (D : Fam) (P : Row) : ends D P ⊆ univ \ P := filter_subset _ _

theorem parts_inside (s : Q ⊆ A) (I : Row) :
    ((A \ I) ∩ Q) = Q \ I ∧ (A ∩ I) ∩ Q = Q ∩ I := by
  constructor
  · ext x
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨s h.1,h.2⟩,h.1⟩⟩
  · ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨s h.1,h.2⟩,h.1⟩⟩

theorem split_both (a : T ⊆ A \ I) (b : Q ⊆ A ∩ I) (Z : Row) :
    ((T ∪ Q) ∩ Z) \ I = T ∩ Z ∧ ((T ∪ Q) ∩ Z) ∩ I = Q ∩ Z := by
  obtain ⟨d,e,_⟩ := cut_parts a b
  constructor
  · conv_rhs => rw [←d]
    ext x; simp; tauto
  · rw [inter_right_comm,e]

theorem inter_bounds (s : Q ⊆ A) (I : Row) :
    (Q \ I).card ≤ (A \ I).card ∧ (Q ∩ I).card ≤ (A ∩ I).card := by
  exact ⟨card_le_card (sdiff_subset_sdiff s (Subset.refl _)),
    card_le_card (inter_subset_inter s (Subset.refl _))⟩

def takeCost (f : ℕ → ℕ → ℕ → ℤ) (I Z V : Row) :=
  f (colour I V) ((V ∩ Z) \ I).card ((V ∩ Z) ∩ I).card

def countProduct (u x k i : ℕ) : ℤ := (x.choose i:ℤ) * (u-x).choose (k-i)

def linkedCost (f : ℕ → ℕ → ℕ → ℤ) (u v x y : ℕ) : ℤ :=
  ∑ l ∈ range 4, ∑ i ∈ range (3-l+1), ∑ j ∈ range (l+1),
     countProduct u x (3-l) i * countProduct v y l j * f l i j

theorem two_draws (A B Z : Row) (i j : ℕ) (g : ℕ → ℕ → ℤ) :
    (∑ T ∈ A.powersetCard i, ∑ Q ∈ B.powersetCard j, g (colour Z T) (colour Z Q)) =
       ∑ x ∈ range (i+1), ∑ y ∈ range (j+1),
        countProduct A.card (A ∩ Z).card i x *
         countProduct B.card (B ∩ Z).card j y * g x y := by
  rw [choose_sum A Z i (fun x => ∑ Q ∈ B.powersetCard j, g x (colour Z Q))]
  refine sum_congr rfl ?_
  intro x _
  rw [choose_sum B Z j (g x),mul_sum]
  have c (V : Row) : (V \ Z).card = V.card - (V ∩ Z).card := by
    have := card_sdiff_add_card_inter V Z; omega
  simp only [countProduct,c,mul_assoc]


end Order16

end Sauer.Links
