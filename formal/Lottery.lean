import Orbit

/- Weighted packing by repeated draws. No independence of different rows is assumed. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Lottery
open scoped Classical
variable {ι : Type*} [Fintype ι]
variable {D : ι → Family α} {w : Finset α → ℕ} {L : ℕ}

/-- The chosen blocks meet the given family only in the current round. -/
def struck (H : Family α) (D : ι → Family α) (i : ι) (A : Finset α) :=
  ∃ B ∈ H ∩ D i, Touch A B

def live (H : Family α) (D : ι → Family α) (i : ι) :=
  H.filter fun A => ¬ struck H D i A

omit [Fintype ι] in
theorem join_pack (i : ι) (d : Packed (D i)) (H : Family α) :
    (H ∩ D i).card + nup (live H D i) ≤ nup H := by
  obtain ⟨M,p⟩ := pack_exists (live H D i)
  have clear : ∀ A ∈ M, ∀ B ∈ H ∩ D i, ¬ Touch A B :=
    fun A a B b t => (mem_filter.mp (p.1 a)).2 ⟨B,b,t⟩
  have dis : Disjoint (H ∩ D i) M :=
    disjoint_left.mpr fun A a b => clear A b A a (self_touch _)
  have pack : Packed ((H ∩ D i) ∪ M) := by
    intro A a B b t
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact d _ (mem_inter.mp a).2 _ (mem_inter.mp b).2 t
    · exact (clear B b A a t.symm).elim
    · exact (clear A a B b t).elim
    · exact p.2.1 A a B b t
  rw [max_nup p,←card_union_of_disjoint dis]
  exact nup_ge (union_subset inter_subset_left (p.1.trans (filter_subset _ _))) pack

/-- A per-block comparison implies the existence of a helpful nonempty draw. -/
theorem helpful {H : Family α} (small : H ⊆ F) (ne : H.Nonempty)
    (pos : ∀ A ∈ F, ∃ i, A ∈ D i)
    (localBound : ∀ A ∈ F, w A * (univ.filter fun i => struck F D i A).card ≤
        L * (univ.filter fun i => A ∈ D i).card) :
    ∃ i, (H ∩ D i).Nonempty ∧
      (∑ A ∈ H, if struck H D i A then w A else 0) ≤ L*(H ∩ D i).card := by
  have byRow (A) (a : A ∈ H) :
      (∑ i, if struck H D i A then w A else 0) ≤ ∑ i, if A ∈ D i then L else 0 := by
    have q : (univ.filter fun i => struck H D i A) ⊆
        (univ.filter fun i => struck F D i A) := by
      intro i e
      obtain ⟨_,B,b,t⟩ := mem_filter.mp e
      exact mem_filter.mpr ⟨mem_univ _,B,mem_inter.mpr
        ⟨small (mem_inter.mp b).1,(mem_inter.mp b).2⟩,t⟩
    rw [←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      mul_comm _ (w A),mul_comm _ L]
    exact (Nat.mul_le_mul_left _ (card_le_card q)).trans (localBound A (small a))
  have tot := sum_le_sum byRow
  rw [sum_comm,sum_comm (s:=H) (t:=(univ : Finset ι))] at tot
  have eq (i : ι) : (∑ A ∈ H, if A ∈ D i then L else 0) = L*(H ∩ D i).card := by
    rw [←sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_comm]
  simp_rw [eq] at tot
  by_contra! h
  obtain ⟨A,a⟩ := ne
  obtain ⟨j,y⟩ := pos _ (small a)
  have e : (H ∩ D j).Nonempty := ⟨A,mem_inter.mpr ⟨a,y⟩⟩
  apply (not_lt_of_ge tot)
  refine sum_lt_sum ?_ ⟨j,mem_univ _,h j e⟩
  intro i _
  by_cases u : (H ∩ D i).Nonempty
  · exact (h i u).le
  rw [not_nonempty_iff_eq_empty.mp u,card_empty,mul_zero]
  exact Nat.zero_le _

theorem packing (D : ι → Family α) (p : ∀ i, Packed (D i))
    (pos : ∀ A ∈ F, ∃ i, A ∈ D i) (w : Finset α → ℕ) (L : ℕ)
    (localBound : ∀ A ∈ F, w A * (univ.filter fun i => struck F D i A).card ≤
        L * (univ.filter fun i => A ∈ D i).card) :
    ∑ A ∈ F, w A ≤ L * nup F := by
  suffices q : ∀ H ⊆ F, ∑ A ∈ H, w A ≤ L * nup H from q F (Subset.refl _)
  intro H
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    intro h
    rcases eq_empty_or_nonempty H with rfl|e
    · simp
    obtain ⟨i,⟨B,b⟩,step⟩ := helpful h e pos localBound
    have sub : live H D i ⊆ H := filter_subset _ _
    have lt : live H D i ⊂ H :=
      ⟨sub, fun r => (mem_filter.mp (r (mem_inter.mp b).1)).2 ⟨B,b,self_touch _⟩⟩
    have pay := Nat.add_le_add step (ih _ lt (sub.trans h))
    have cap := Nat.mul_le_mul_left L (join_pack i (p i) H)
    rw [Nat.mul_add] at cap
    rw [←sum_filter,live,sum_filter_add_sum_filter_not] at pay
    exact pay.trans cap

end Lottery

end Sauer.Links
