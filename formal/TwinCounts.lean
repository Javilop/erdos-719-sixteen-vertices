import JointCounts

/- Pairs of blocks with a common face, and the two linear terms. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}

def twice (n : ℕ) : ℤ := n * ((n:ℤ)-1)
def off (A B : Row) : ℤ := 1 - if A = B then 1 else 0

theorem off_sum (D : Fam) : (∑ A ∈ D, ∑ B ∈ D, off A B) = twice D.card := by
  calc
    _ = ∑ _A ∈ D, ((D.card:ℤ) - 1) := by
      refine sum_congr rfl ?_
      intro A a
      simp [off,sum_sub_distrib,a]
    _ = _ := by simp [twice]; ring

theorem two_blocks (a : A.card = 4) (q : Q.card = 4) :
    ((supers (layer Pt 5) (A ∪ Q)).card : ℤ)*off A Q =
      ((A ∩ Q).card.choose 3 : ℤ)*off A Q := by
  by_cases e : A = Q
  · simp [off,e]
  have h : (A ∩ Q).card < 4 := by
    by_contra! less
    have d : A ∩ Q = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact e (eq_of_subset_of_card_le (show A ⊆ Q from d ▸ inter_subset_right) (by omega))
  have b := card_union_add_card_inter A Q
  by_cases m : (A ∩ Q).card = 3
  · rw [one_above (show (A ∪ Q).card = 5 by omega),m,Nat.choose_self]
  rw [empty_above (show 5 < (A ∪ Q).card by omega),card_empty,
    Nat.choose_eq_zero_of_lt (by omega : (A ∩ Q).card < 3)]

theorem twin_sum (s : Uniform 4 F) :
    (∑ U ∈ layer Pt 5, twice (subrows F U).card) =
      ∑ T ∈ layer Pt 3, twice (valence F T) := by
  have t := double_up F F (layer Pt 5) off
  have d := double_down F F 3 off
  simp_rw [off_sum] at t d
  rw [t]
  unfold valence
  rw [d]
  exact sum_congr rfl fun _ a => sum_congr rfl fun _ b => two_blocks (s _ a) (s _ b)

theorem no_valence (e : T.card = 3) (f : T ∉ G) : valence (tet G) T = 0 := by
  rw [valence,card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro A a
  exact f ((simplex.mp (over.mp a).1).2 (mem_powersetCard.mpr ⟨(over.mp a).2,e⟩))

theorem twins (h : G.IsUniform 3) :
    (∑ U ∈ layer Pt 5, twice (subrows (tet G) U).card) =
      ∑ T ∈ G, twice (valence (tet G) T) := by
  rw [twin_sum (sz_tet G)]
  symm
  apply sum_subset (insideG h)
  intro T a b
  simp [no_valence (on_layer.mp a) b,twice]

theorem one_block (G : Fam) :
    (∑ U ∈ layer Pt 5, ((subrows (tet G) U).card : ℤ)) = ((tet G).card : ℤ)*12 := by
  have d := down_sum (sz_tet G) (by decide : 4 ≤ 5)
  rw [Fintype.card_fin,show (16-4:ℕ).choose (5-4) = 12 by decide] at d
  exact_mod_cast d

theorem hole_total (G : Fam) :
    (∑ U ∈ layer Pt 5, ((subrows (holes G) U).card : ℤ)) = ((holes G).card : ℤ)*78 := by
  have d := down_sum (sz_holes G) (by decide : 3 ≤ 5)
  rw [Fintype.card_fin,show (16-3:ℕ).choose (5-3) = 78 by decide] at d
  exact_mod_cast d

end Order16

end Sauer.Links
