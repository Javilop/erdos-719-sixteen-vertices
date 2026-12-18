import Ends16

/- Cancellation of all pair and pair-triple transfers. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem linked_sum (s : Q ⊆ A) (I : Row) (f : ℕ → ℕ → ℕ → ℤ) :
    (∑ V ∈ A.powersetCard 3, takeCost f I Q V) =
      linkedCost f (A \ I).card (A ∩ I).card (Q \ I).card (Q ∩ I).card := by
  obtain ⟨i,j⟩ := parts_inside s I
  rw [split_sum A I 3,linkedCost]
  refine sum_congr rfl ?_
  intro l _
  have g := two_draws (A \ I) (A ∩ I) Q (3-l) l (f l)
  rw [i,j] at g
  rw [←g]
  refine sum_congr rfl ?_
  intro X a
  refine sum_congr rfl ?_
  intro Y b
  obtain ⟨h,_⟩ := mem_powersetCard.mp a
  obtain ⟨k,z⟩ := mem_powersetCard.mp b
  obtain ⟨_,w,_⟩ := cut_parts h k
  obtain ⟨c,d⟩ := split_both h k Q
  rw [takeCost,c,d,colour,w,z]
  rfl

abbrev PairPay := ℕ → ℕ → ℕ → ℕ → ℤ

def pairPrice (I : Row) (f : PairPay) (U P : Row) (D : Fam) : ℤ :=
  f (colour I P) (colour I (U \ P)) ((ends D P) \ I).card ((ends D P) ∩ I).card

def pairSlice (I : Row) (f : PairPay) (U : Row) (B : Fam) : ℤ :=
  ∑ P ∈ U.powersetCard 2, pairPrice I f U P B

def fullPairCost (I : Row) (f : PairPay) (D : Fam) (P : Row) : ℤ :=
  linkedCost (f (colour I P)) ((16-I.card)-(2-colour I P)) (I.card-colour I P)
    ((ends D P) \ I).card ((ends D P) ∩ I).card

theorem pair_slice_sum (D : Fam) (I : Row) (f : PairPay) :
    (∑ U ∈ layer Pt 5, pairSlice I f U (subrows D U)) =
      ∑ P ∈ layer Pt 2, fullPairCost I f D P := by
  unfold pairSlice
  rw [weighted_on (layer Pt 5) 2 (fun P U => pairPrice I f U P (subrows D U))]
  apply sum_congr rfl
  intro P p
  have t := on_layer.mp p
  rw [extensions_sum P t (by decide : 2 ≤ 5)]
  have g := linked_sum (ends_sub D P) I (f (colour I P))
  rw [(outside I P).1,(outside I P).2,t] at g
  rw [fullPairCost,←g]
  change (∑ Y ∈ (univ \ P).powersetCard 3, pairPrice I f (P ∪ Y) P (subrows D (P ∪ Y))) = _
  apply sum_congr rfl
  intro Y y
  have c : (P ∪ Y) \ P = Y := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun b =>
      ⟨Or.inr b,(mem_sdiff.mp ((mem_powersetCard.mp y).1 b)).2⟩⟩
  rw [pairPrice,c,ends_restrict]
  rfl

def tripleFee (D : Fam) (f : ℕ → ℤ) (T : Row) : ℤ :=
  ∑ P ∈ T.powersetCard 2, f (deg2 D P)

theorem fees (D B : Fam) (f : ℕ → ℤ) :
    (∑ T ∈ B, tripleFee D f T) =
      ∑ P ∈ layer Pt 2, ((supers B P).card:ℤ)*f (deg2 D P) := by
  unfold tripleFee
  rw [weighted_on B 2 (fun P _ => f (deg2 D P))]
  simp only [sum_const,nsmul_eq_mul]

theorem pair_fee_balance (u : G.IsUniform 3) (f g : ℕ → ℤ) :
    (∑ T ∈ G, tripleFee (holes G) f T) + (∑ T ∈ holes G, tripleFee (holes G) g T) =
    ∑ P ∈ layer Pt 2, (((14:ℤ)-deg2 (holes G) P)*f (deg2 (holes G) P) +
      (deg2 (holes G) P:ℤ)*g (deg2 (holes G) P)) := by
  rw [fees,fees,←sum_add_distrib]
  apply sum_congr rfl
  intro P p
  have e : deg2 (holes G) P + (supers G P).card = 14 := extend_pair u (on_layer.mp p)
  rw [show (14:ℤ)-deg2 (holes G) P = ((supers G P).card:ℤ) by omega]
  rfl


end Order16

end Sauer.Links
