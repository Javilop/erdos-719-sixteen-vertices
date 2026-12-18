import FaceStats

/- Dual spill terms for ordered pairs of neighbouring faces. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def SpreadLaw (f : ℕ → ℕ → ℤ) : Prop :=
  ∀ c, 1 ≤ c → c ≤ 13 → f c (13-c) = 0 ∧
    ∀ x y, x ≤ y → y ≤ 13 → f c y ≤ f c x

def rowCost (f : ℕ → ℕ → ℤ) (G : Fam) (T : Row) : ℤ :=
  ∑ P ∈ T.powersetCard 2, f (valence (tet G) T) (deg2 (holes G) P)

def blockCost (f : ℕ → ℕ → ℤ) (G : Fam) (A T : Row) : ℤ :=
  ∑ R ∈ A.powersetCard 3, f (valence (tet G) T) (13-valence (tet G) R)

theorem spread_one {f : ℕ → ℕ → ℤ} (law : SpreadLaw f) (h : G.IsUniform 3)
    (a : A ∈ tet G) (t : T ∈ A.powersetCard 3) : blockCost f G A T ≤ rowCost f G T := by
  obtain ⟨diag,anti⟩ := law _ (positive_valence a t) (valence_range h ((simplex.mp a).2 t))
  obtain ⟨x,out,e,b⟩ := other_faces (sz_tet G _ a) t
    (fun R => f (valence (tet G) T) (13-valence (tet G) R)) diag
  unfold blockCost rowCost
  rw [b]
  apply sum_le_sum
  intro P p
  obtain ⟨s,c⟩ := mem_powersetCard.mp p
  have q : x ∉ P := fun i => out (s i)
  have g : insert x P ∈ G := by
    refine (simplex.mp a).2 (mem_powersetCard.mpr ⟨?_,by rw [card_insert_of_notMem q,c]⟩)
    rw [e]
    exact insert_subset_insert x s
  have j := valence_upper h g (mem_powersetCard.mpr ⟨subset_insert _ _,c⟩)
  exact anti _ _ (by omega) (by omega)

theorem spread {f : ℕ → ℕ → ℤ} (law : SpreadLaw f) (h : G.IsUniform 3) :
    (∑ A ∈ tet G, ∑ T ∈ A.powersetCard 3, blockCost f G A T) ≤
      ∑ T ∈ G, (valence (tet G) T : ℤ) * rowCost f G T := by
  rw [←face_sum h]
  exact sum_le_sum fun _ a => sum_le_sum fun _ t => spread_one law h a t


end Order16

end Sauer.Links
