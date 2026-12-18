import Rename16

/- Reduction of the five-set inequalities to a marked ten-bit board. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem rename_score (e : Relab) (w : Rates) (d : Bool) (b : ℕ) (I U : Row) (D : Fam) :
    localScore w d b (I.image e) (U.image e) (rename e D) =
      localScore w d b I U D := by
  simp only [localScore,rename_blank,rename_card,localStep,arms,fans,localPairs,
    rename_pc,rename_sum,rename_col,rename_tag,rename_end,rename_under,
    ←image_sdiff _ _ e.injective,←image_inter _ _ e.injective,card_image_of_injective _ e.injective,
    fan,starRatio,fanEntry,off,image_inj e.injective]

def BoardLaw (w : Prices) (d : Bool) (b : ℕ) : Prop :=
  ∀ j ≤ b, ∀ D ⊆ board.powersetCard 3,
    clean (flags b j) board D → w.g j ≤ localScore w.toRates d b (flags b j) board D

theorem standard_board {w : Prices} {d : Bool} {b : ℕ}
    (m : b ≤ 4) (q : BoardLaw w d b) : GP w d b := by
  intro G I i r U u
  let j := colour I U
  have v : j ≤ b := (colour_size I U).trans r.le
  obtain ⟨a,c⟩ := flag_sizes m v
  obtain ⟨e,g,h⟩ := same_labels (r.trans a.symm)
    ((on_layer.mp u).trans board_size.symm) c.symm
  let D := subrows (holes G) U
  have s : rename e D ⊆ board.powersetCard 3 := by
    rw [←h,rename_pc]
    exact image_subset_image (inside_holes G U)
  have f : clean (flags b j) board (rename e D) := by
    rw [←h,←g]
    exact rename_clean (local_clean i U)
  have t := q _ v _ s f
  rw [←h,←g,rename_score,←r] at t
  rw [←local_score_eq]
  exact t

theorem board_from_masks {w : Prices} {d : Bool} {b : ℕ}
    (checks : ∀ j ≤ b, ∀ m < 1024, onBoard w d b j (readMask cells m) = true) :
    BoardLaw w d b := by
  intro j u D v c
  obtain ⟨m,l,rfl⟩ := board_patterns v
  have h := checks _ u _ l
  rw [onBoard,if_pos c,decide_eq_true_eq] at h
  exact h


end Order16

end Sauer.Links
