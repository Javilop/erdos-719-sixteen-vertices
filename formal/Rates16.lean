import PairSums

/- Integer scores on five-sets, vertices, pairs, triples and tetrahedra. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


/-- We work at twice the printed scale. The contributions of two distinct
objects are summed in both orders, so their rates need no doubling. -/
structure Rates where
  block : ℤ
  twin : ℤ
  cross : ℤ
  step : ℕ → ℕ → ℤ
  arm : ℕ → ℕ → ℤ
  star : ℕ → ℕ → ℕ → ℤ
  pair : PairPay
  present : ℕ → ℤ
  absent : ℕ → ℤ
  moment : ℤ
  face : ℕ → ℤ
  spread : ℕ → ℕ → ℤ

structure Prices extends Rates where
  g : ℕ → ℤ
  v : ℕ → ℤ
  p : ℕ → ℤ
  t : ℤ
  f : ℤ

def unitCost (dense : Bool) : ℤ := if dense then 31200000 else 20000000

def scale : ℕ := 2340000000

def tally (dense : Bool) (G : Fam) : ℤ :=
  unitCost dense * ((holes G).card:ℤ)*78 + 2 * scale * nup (tet G)

def fiveScore (w : Rates) (dense : Bool) (G : Fam) (I U : Row) : ℤ :=
  let D := subrows (holes G) U
  let z := (subrows (tet G) U).card
  unitCost dense * D.card + w.block*z + w.twin*twice z + w.cross*(2*((z:ℤ)*D.card)) +
    cons I (holes G) w.step U + arms I w.arm D + fans I w.star D + pairSlice I w.pair U D

def vertexScore (w : Rates) (D : Fam) (I : Row) (x : Pt) : ℤ :=
  let d := nearCount D I {x};
  -(4*w.moment*((supers D {x}).card:ℤ)^2) -
    78*spokes (w.arm (mark I x)) d - 12*wedges (w.star (mark I x)) d

def pairScore (w : Rates) (D : Fam) (I P : Row) : ℤ :=
  let t := deg2 D P;
  -(12*w.moment*(t:ℤ)^2) - (((14:ℤ)-t)*w.present t + (t:ℤ)*w.absent t) -
    fullPairCost I w.pair D P

def payFace (w : Rates) (G : Fam) (T : Row) : ℤ :=
  let c := valence (tet G) T
  (c:ℤ)*w.face c + w.twin*twice c + w.cross*((c:ℤ) * loss (holes G) T) +
    (c:ℤ)*rowCost w.spread G T

def missingScore (w : Rates) (D : Fam) (T : Row) : ℤ :=
  tripleFee D w.absent T + w.moment*(loss D T : ℤ)^2

def presentScore (w : Rates) (G : Fam) (T : Row) : ℤ :=
  tripleFee (holes G) w.present T + w.moment*(loss (holes G) T : ℤ)^2 - payFace w G T

def blockScore (w : Rates) (G : Fam) (A : Row) : ℤ :=
  2 * (credit (tet G) scale A:ℤ) - 12*w.block +
   ∑ T ∈ A.powersetCard 3, (w.face (valence (tet G) T) + blockCost w.spread G A T)

def net (w : Rates) (dense : Bool) (G : Fam) (I : Row) : ℤ :=
  (∑ U ∈ layer Pt 5, fiveScore w dense G I U) +
  (∑ x : Pt, vertexScore w (holes G) I x) +
  (∑ P ∈ layer Pt 2, pairScore w (holes G) I P) +
  (∑ T ∈ holes G, missingScore w (holes G) T) +
  (∑ T ∈ G, presentScore w G T) +
  (∑ A ∈ tet G, blockScore w G A)

theorem triple_parts (h : G.IsUniform 3) (f : Row → ℤ) :
    (∑ T ∈ holes G, f T) + (∑ T ∈ G, f T) = ∑ T ∈ layer Pt 3, f T :=
  sum_sdiff (insideG h)

theorem total_missing (h : G.IsUniform 3) : (holes G).card + G.card = 560 := by
  rw [holes,card_sdiff_add_card_eq_card (insideG h),layer16]
  decide

theorem packed_cost (G : Fam) :
    (∑ A ∈ tet G, (credit (tet G) scale A:ℤ)) ≤ (scale:ℤ)*nup (tet G) := by
  exact_mod_cast weight_sixteen (sz_tet G) scale


end Order16

end Sauer.Links
