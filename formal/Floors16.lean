import Totals16

/- Summing the lower bounds, including the sign of the tetrahedron minimum. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


structure Floors (w : Prices) (dense : Bool) (G : Fam) (I : Row) : Prop where
  five : ∀ U ∈ layer Pt 5, w.g (colour I U) ≤ fiveScore w.toRates dense G I U
  point : ∀ x : Pt, w.v (mark I x) ≤ vertexScore w.toRates (holes G) I x
  pair : ∀ P ∈ layer Pt 2, w.p (colour I P) ≤ pairScore w.toRates (holes G) I P
  missing : ∀ T ∈ holes G, w.t ≤ missingScore w.toRates (holes G) T
  present : ∀ T ∈ G, w.t ≤ presentScore w.toRates G T
  tetra : ∀ A ∈ tet G, w.f ≤ blockScore w.toRates G A

def counted (b k : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (k+1), (((16-b).choose (k-i) * b.choose i : ℕ):ℤ)*g i

def minimumCost (w : Prices) (b : ℕ) : ℤ :=
  counted b 5 w.g + counted b 1 w.v + counted b 2 w.p +
    560*w.t + 1820*min 0 w.f

variable {w : Prices} {d : Bool}

theorem point_floor (o : Floors w d G I) :
    counted I.card 1 w.v ≤ ∑ x : Pt, vertexScore w.toRates (holes G) I x := by
  let f (P : Row) := ∑ x ∈ P, vertexScore w.toRates (holes G) I x
  have law (P) (p : P ∈ layer Pt 1) : w.v (colour I P) ≤ f P := by
    obtain ⟨x,rfl⟩ := card_eq_one.mp (on_layer.mp p)
    rw [show f {x} = _ from sum_singleton _ _]
    exact o.point x
  have q := lower_layer I 1 f w.v law
  rw [show layer Pt 1 = univ.powersetCard 1 from rfl, single_sum] at q
  simp only [f,sum_singleton] at q
  exact q

theorem triple_floor (h : G.IsUniform 3) (o : Floors w d G I) :
    560*w.t ≤ (∑ T ∈ holes G, missingScore w.toRates (holes G) T) +
      (∑ T ∈ G, presentScore w.toRates G T) := by
  have p := add_le_add (sum_le_sum o.missing) (sum_le_sum o.present)
  simp only [sum_const,nsmul_eq_mul,←add_mul,←Nat.cast_add,total_missing h] at p
  norm_num at p
  exact p

theorem block_floor (o : Floors w d G I) :
    1820*min 0 w.f ≤ ∑ A ∈ tet G, blockScore w.toRates G A := by
  have s : tet G ⊆ layer Pt 4 := fun _ h => on_layer.mpr (sz_tet G _ h)
  have c := card_le_card s
  rw [layer16,show Nat.choose 16 4 = 1820 by decide] at c
  calc
    _ ≤ ((tet G).card:ℤ)*min 0 w.f :=
      mul_le_mul_of_nonpos_right (by omega) (min_le_left _ _)
    _ ≤ ((tet G).card:ℤ)*w.f := mul_le_mul_of_nonneg_left (min_le_right _ _) (by simp)
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum o.tetra

theorem net_lower (h : G.IsUniform 3) (o : Floors w d G I) :
    minimumCost w I.card ≤ net w.toRates d G I := by
  have five : counted I.card 5 w.g ≤ _ := lower_layer I 5 _ _ o.five
  have point := point_floor o
  have pair : counted I.card 2 w.p ≤ _ := lower_layer I 2 _ _ o.pair
  have tri := triple_floor h o
  have block := block_floor o
  rw [minimumCost,net]
  omega

def threshold (dense : Bool) : ℤ :=
  if dense then 466502400000 else 349440000000

structure Sufficient (w : Prices) (d : Bool) (b : ℕ) : Prop where
  law : SpreadLaw w.spread
  high : threshold d < minimumCost w b

theorem price_result (h : G.IsUniform 3) (o : Floors w d G I)
    (s : Sufficient w d I.card) : threshold d < tally d G :=
  s.high.trans_le ((net_lower h o).trans (net_upper h I _ d s.law))


end Order16

end Sauer.Links
