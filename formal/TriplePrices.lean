import PointPrices

/- Missing and present triples reduce to three ordered degrees and one valence. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def tMiss (w : Rates) (i j k : ℕ) : ℤ :=
  (w.absent i + (w.absent j + w.absent k)) + w.moment*((i+(j+k):ℕ):ℤ)^2

def tGive (w : Rates) (i j k c : ℕ) : ℤ :=
  let d := i+(j+k)
  w.present i + (w.present j + w.present k) + w.moment*(d:ℤ)^2 -
    ((c:ℤ)*w.face c + w.twin*twice c + w.cross*((c:ℤ)*d) +
     (c:ℤ)*(w.spread c i + (w.spread c j + w.spread c k)))

def TM (w : Prices) : Prop :=
  ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k ≤ 14 → w.t ≤ tMiss w.toRates i j k
def TG (w : Prices) : Prop :=
  ∀ i j k c, i ≤ j → j ≤ k → 13 ≤ c+(i+(j+k)) → k+c ≤ 13 →
    w.t ≤ tGive w.toRates i j k c

theorem order3Row {A : Fam} (sz : A.card = 3) (g : Row → ℕ) :
    ∃ x y z, ({z,y,x} : Fam) = A ∧ g z ≤ g y ∧ g y ≤ g x := by
  obtain ⟨z,a,m⟩ := exists_min_image A g (card_pos.mp (by omega))
  have b : (A.erase z).card = 2 := by rw [card_erase_of_mem a,sz]
  obtain ⟨y,c,n⟩ := exists_min_image (A.erase z) g (card_pos.mp (by omega))
  obtain ⟨x,h⟩ := card_eq_one.mp
    (show ((A.erase z).erase y).card = 1 by rw [card_erase_of_mem c,b])
  have d : x ∈ (A.erase z).erase y := h.symm ▸ mem_singleton_self _
  refine ⟨x,y,z,?_,m _ (mem_erase.mp c).2,n _ (mem_erase.mp d).2⟩
  rw [←h,insert_erase c,insert_erase a]

theorem triple_order (t : T.card = 3) (D : Fam) :
    ∃ X Y Z : Row, ({X,Y,Z} : Fam) = T.powersetCard 2 ∧
     X ∉ ({Y,Z} : Fam) ∧ Y ≠ Z ∧ deg2 D X ≤ deg2 D Y ∧ deg2 D Y ≤ deg2 D Z := by
  have q : (T.powersetCard 2).card = 3 := by rw [card_powersetCard,t]; decide
  obtain ⟨Z,Y,X,e,o,p⟩ := order3Row q (deg2 D)
  refine ⟨X,Y,Z,e,?_,?_,o,p⟩
  · rw [←e] at q
    intro f
    rw [insert_eq_of_mem f] at q
    have := card_insert_le Y ({Z} : Fam); rw [card_singleton] at this; omega
  · intro j
    rw [←e,j] at q
    rw [insert_eq_of_mem (mem_singleton_self Z)] at q
    have := card_insert_le X ({Z} : Fam); rw [card_singleton] at this; omega

variable {w : Prices}

theorem miss_estimate (h : G.IsUniform 3) (o : TM w) (t : T ∈ holes G) :
    w.t ≤ missingScore w.toRates (holes G) T := by
  obtain ⟨X,Y,Z,e,s,r,i,j⟩ := triple_order (sz_holes G _ t) (holes G)
  have a : X ∈ T.powersetCard 2 := by rw [←e]; simp
  have b : Z ∈ T.powersetCard 2 := by rw [←e]; simp
  have l : 1 ≤ deg2 (holes G) X := card_pos.mpr ⟨T,over.mpr ⟨t,(mem_powersetCard.mp a).1⟩⟩
  have g : deg2 (holes G) Z + (supers G Z).card = 14 := extend_pair h (mem_powersetCard.mp b).2
  have u := o _ _ _ l i j (by omega)
  simp only [missingScore,tripleFee,loss,←e,sum_insert s,sum_pair r]
  exact u

theorem give_estimate (h : G.IsUniform 3) (o : TG w) (t : T ∈ G) :
    w.t ≤ presentScore w.toRates G T := by
  obtain ⟨X,Y,Z,e,s,r,i,j⟩ := triple_order (h _ t) (holes G)
  have b : Z ∈ T.powersetCard 2 := by rw [←e]; simp
  have l := valence_lower h t
  simp only [loss,←e,sum_insert s,sum_pair r] at l
  have u := o _ _ _ _ i j l (valence_upper h t b)
  simp only [presentScore,payFace,tripleFee,rowCost,loss,←e,sum_insert s,sum_pair r]
  exact u


end Order16

end Sauer.Links
