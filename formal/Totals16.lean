import Rates16

/- The global upper bound on the sum of the five scores. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem five_sum (h : G.IsUniform 3) (I : Row) (w : Rates) (dense : Bool) :
    (∑ U ∈ layer Pt 5, fiveScore w dense G I U) =
      unitCost dense * ((holes G).card:ℤ)*78 + w.block*(tet G).card*12 +
      w.twin*(∑ T ∈ G, twice (valence (tet G) T)) +
      w.cross*(∑ T ∈ G, (valence (tet G) T : ℤ)*loss (holes G) T) +
      78*(∑ x : Pt, spokes (w.arm (mark I x)) (nearCount (holes G) I {x})) +
      12*(∑ x : Pt, wedges (w.star (mark I x)) (nearCount (holes G) I {x})) +
      (∑ P ∈ layer Pt 2, fullPairCost I w.pair (holes G) P) := by
  simp only [fiveScore,sum_add_distrib]
  rw [←mul_sum,←mul_sum,←mul_sum,←mul_sum,hole_total,one_block,twins h,cross_sum h,
    cons_total,spokes_total (sz_holes G),wedges_total (sz_holes G),pair_slice_sum]
  simp only [add_zero,mul_assoc]

theorem vp_sum (h : G.IsUniform 3) (I : Row) (w : Rates) :
    (∑ x : Pt, vertexScore w (holes G) I x) + (∑ P ∈ layer Pt 2, pairScore w (holes G) I P) =
    -(w.moment * ∑ T ∈ layer Pt 3, (loss (holes G) T : ℤ)^2) -
    78*(∑ x : Pt, spokes (w.arm (mark I x)) (nearCount (holes G) I {x})) -
    12*(∑ x : Pt, wedges (w.star (mark I x)) (nearCount (holes G) I {x})) -
    (∑ P ∈ layer Pt 2, fullPairCost I w.pair (holes G) P) -
    (∑ T ∈ G, tripleFee (holes G) w.present T) - (∑ T ∈ holes G, tripleFee (holes G) w.absent T) := by
  simp only [vertexScore,pairScore,sum_sub_distrib,sum_neg_distrib,←mul_sum]
  rw [←pair_fee_balance h,square_loss (sz_holes G)]
  ring

theorem block_sum (h : G.IsUniform 3) (w : Rates) :
    (∑ A ∈ tet G, blockScore w G A) =
      2 * (∑ A ∈ tet G, (credit (tet G) scale A:ℤ)) - 12*w.block*(tet G).card +
      (∑ T ∈ G, (valence (tet G) T : ℤ) * w.face (valence (tet G) T)) +
      (∑ A ∈ tet G, ∑ T ∈ A.powersetCard 3, blockCost w.spread G A T) := by
  simp only [blockScore,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  rw [face_sum h (fun T => w.face (valence (tet G) T))]
  ring

theorem net_eq (h : G.IsUniform 3) (I : Row) (w : Rates) (dense : Bool) :
    net w dense G I =
      unitCost dense * ((holes G).card:ℤ)*78 +
      2 * (∑ A ∈ tet G, (credit (tet G) scale A:ℤ)) +
      (∑ A ∈ tet G, ∑ T ∈ A.powersetCard 3, blockCost w.spread G A T) -
      (∑ T ∈ G, (valence (tet G) T : ℤ) * rowCost w.spread G T) := by
  rw [net,five_sum h,add_assoc _ (∑ x : Pt, vertexScore w (holes G) I x)
    (∑ P ∈ layer Pt 2, pairScore w (holes G) I P),vp_sum h,block_sum h,
    ←triple_parts h (fun T => (loss (holes G) T : ℤ)^2)]
  simp only [missingScore,presentScore,payFace,sum_sub_distrib,sum_add_distrib,←mul_sum]
  ring

theorem net_upper (h : G.IsUniform 3) (I : Row) (w : Rates) (dense : Bool)
    (law : SpreadLaw w.spread) : net w dense G I ≤ tally dense G := by
  rw [net_eq h,tally,mul_assoc (2:ℤ) (scale:ℤ)]
  have := packed_cost G
  have z := spread law h
  omega


end Order16

end Sauer.Links
