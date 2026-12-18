import TriplePrices

/- Tetrahedron tests and the two conclusions from integral price certificates. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def fLine (w : Rates) (i j k l c : ℕ) : ℤ :=
  w.face c + (w.spread c (13-i) + (w.spread c (13-j) + (w.spread c (13-k) + w.spread c (13-l))))

def fEval (w : Rates) (i j k l : ℕ) : ℤ :=
  let p := fLine w i j k l
  2 * (weight scale l k j i:ℤ) - 12*w.block +
   (p i + (p j + (p k + p l)))

def FP (w : Prices) : Prop :=
  ∀ i j k l, 1 ≤ i → i ≤ j → j ≤ k → k ≤ l → l ≤ 13 → w.f ≤ fEval w.toRates i j k l

variable {w : Prices} {d : Bool}

theorem four_face_sum {x y z t : Pt} (a : A.card = 4) (e : ({t,z,y,x} : Row) = A)
    (f : Row → ℤ) :
    (∑ T ∈ A.powersetCard 3, f T) =
     f (A.erase t) + (f (A.erase z) + (f (A.erase y) + f (A.erase x))) := by
  obtain ⟨i,j,k⟩ := distinct4 a e
  rw [next_face f a]
  conv_lhs =>
    arg 1
    rw [←e]
  rw [sum_insert i,sum_insert j,sum_pair k]

theorem f_estimate (h : G.IsUniform 3) (o : FP w) (a : A ∈ tet G) :
    w.f ≤ blockScore w.toRates G A := by
  have g := sz_tet G _ a
  obtain ⟨x,y,z,t,e,b,c,d,p⟩ := credit_spec (tet G) scale g
  have h1 : t ∈ A := by rw [←e]; simp
  have h4 : x ∈ A := by rw [←e]; simp
  have low : 1 ≤ cdeg (tet G) A t := positive_valence a
    (mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem h1,g]⟩)
  have high : cdeg (tet G) A x ≤ 13 := valence_range h ((simplex.mp a).2
    (mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem h4,g]⟩))
  have r := o _ _ _ _ low b c d high
  simp only [blockScore,p,blockCost,four_face_sum g e]
  exact r

def GP (w : Prices) (d : Bool) (b : ℕ) : Prop :=
  ∀ G I, Instance d G I → I.card = b → ∀ U ∈ layer Pt 5, w.g (colour I U) ≤ fiveScore w.toRates d G I U

structure Certificate (w : Prices) (d : Bool) (b : ℕ) : Prop extends Sufficient w d b where
  five : GP w d b
  vertex : VP w d b
  pair : PP w b
  holes : TM w
  triples : TG w
  blocks : FP w

theorem certificate_bound (s : Instance d G I) (o : Certificate w d I.card) :
    threshold d < tally d G := by
  have h := s.unif
  have v : Floors w d G I :=
    ⟨o.five _ _ s rfl,v_estimate s o.vertex,fun _ => p_estimate (sz_holes G) o.pair,
      fun _ => miss_estimate h o.holes,fun _ => give_estimate h o.triples,
      fun _ => f_estimate h o.blocks⟩
  exact price_result h v o.toSufficient

def AllFive : Prop := ∀ b ≤ 4, ∃ w, Certificate w false b

theorem exclude_low_cost (o : AllFive) : FiniteBound := by
  intro G h I z
  obtain ⟨w,a⟩ := o _ z.size
  have e := certificate_bound (normal_instance h z) a
  have t := total_missing h
  norm_num only [threshold,tally,unitCost,Bool.false_eq_true,if_false,scale,
    Nat.cast_ofNat,Nat.cast_zero,tet] at e
  omega

theorem dense_inequality (o : Certificate w true 0) (h : G.IsUniform 3) :
    13 * G.card ≤ 25 * nup (simplices G 3) + 4787 := by
  have e := certificate_bound (dense_instance h) o
  have t := total_missing h
  norm_num only [threshold,tally,unitCost,if_true,scale,Nat.cast_ofNat,tet] at e
  omega

theorem dense_31 (o : Certificate w true 0) (h : G.IsUniform 3) (v : 426 ≤ G.card) :
    31 ≤ nup (simplices G 3) := by
  have := dense_inequality o h
  omega


end Order16

end Sauer.Links
