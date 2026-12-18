import Floors16

/- The finite tests for vertex and pair profiles. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def cap (d : Bool) (c : ℕ) : ℕ := if d then 105 else if c = 0 then 26 else 46

structure Instance (d : Bool) (G : Fam) (I : Row) : Prop where
  unif : G.IsUniform 3
  clear : ∀ A ∈ tet G, Disjoint A I
  bound : ∀ x : Pt, (supers (holes G) {x}).card ≤ cap d (mark I x)

theorem normal_instance (h : G.IsUniform 3) (z : Fits G I) : Instance false G I := by
  refine ⟨h,z.outside,?_⟩
  intro x
  have := z.all x
  have p := vertex_degree h x
  rw [cap,colour_point]
  by_cases a : x ∈ I
  · simp [a]; omega
  · have := z.unmarked x a
    simp [a]; omega

theorem dense_instance (h : G.IsUniform 3) : Instance true G ∅ := by
  refine ⟨h,fun _ _ => disjoint_empty_right _,?_⟩
  intro x
  have := vertex_degree h x
  change _ ≤ 105
  omega

def vEval (w : Rates) (c i j k : ℕ) : ℤ :=
  let v := w.arm c
  let s := w.star c
  let a := (i:ℤ)
  let b := (j:ℤ)
  let e := (k:ℤ)
  0 - 4*w.moment*((i+j+k:ℕ):ℤ)^2 -
    78*(a*v 0+b*v 1+e*v 2) -
    12*(((a*a-a)*s 0 0 + a*b*s 0 1 + a*e*s 0 2) +
      (b*a*s 1 0 + (b*b-b)*s 1 1 + b*e*s 1 2) +
      (e*a*s 2 0 + e*b*s 2 1 + (e*e-e)*s 2 2))

def pEval (w : Rates) (b r x y : ℕ) : ℤ :=
  let t := x+y
  0 - 12*w.moment*(t:ℤ)^2 -
     (((14:ℤ)-t)*w.present t + (t:ℤ)*w.absent t) -
    linkedCost (w.pair r) (16-b-(2-r)) (b-r) x y

def VP (w : Prices) (d : Bool) (b : ℕ) : Prop :=
  ∀ c, c ≤ 1 → c ≤ b → ∀ i j k,
    i ≤ (16-b-(1-c)).choose 2 → j ≤ (16-b-(1-c))*(b-c) → k ≤ (b-c).choose 2 →
    i+j+k ≤ cap d c → w.v c ≤ vEval w.toRates c i j k

def PP (w : Prices) (b : ℕ) : Prop :=
  ∀ r, r ≤ 2 → r ≤ b → ∀ x y, x ≤ 16-b-(2-r) → y ≤ b-r →
    w.p r ≤ pEval w.toRates b r x y

variable {w : Prices} {d : Bool}

theorem point_eval (s : Uniform 3 D) (I : Row) (x : Pt) (f : Rates) :
    vertexScore f D I x =
      vEval f (mark I x) (nearCount D I {x} 0) (nearCount D I {x} 1) (nearCount D I {x} 2) := by
  have c := sum_groupCount (tag_range s I {x})
  rw [card_singleton] at c
  change (∑ i ∈ range 3, nearCount D I {x} i) = _ at c
  simp only [vertexScore,←c,vEval,spokes,wedges,orderedPairs,
    sum_range_succ,sum_range_zero,zero_add,zero_sub]
  norm_num

theorem v_estimate (s : Instance d G I) (o : VP w d I.card) (x : Pt) :
    w.v (mark I x) ≤ vertexScore w.toRates (holes G) I x := by
  rw [point_eval (sz_holes G)]
  have l := colour_le I {x}
  rw [card_singleton] at l
  have e (l : ℕ) := near_cap (l:=l) (sz_holes G) I {x}
  have c := sum_groupCount (tag_range (sz_holes G) I {x})
  rw [card_singleton] at c
  rw [card_singleton] at e
  apply o _ l (colour_size _ _)
  · simpa [mark] using e (l:=0) (by decide)
  · simpa [mark,Nat.choose_one_right] using e (l:=1) (by decide)
  · simpa [mark] using e (l:=2) (by decide)
  · change (∑ i ∈ range 3, nearCount (holes G) I {x} i) = _ at c
    simp only [sum_range_succ,sum_range_zero,zero_add] at c
    exact c.trans_le (s.bound x)

theorem p_estimate (s : Uniform 3 D) (o : PP w I.card) (p : P ∈ layer Pt 2) :
    w.p (colour I P) ≤ pairScore w.toRates D I P := by
  have c := on_layer.mp p
  have e := colour_count I (ends D P)
  unfold colour at e
  rw [ends_eq s c] at e
  have b := inter_bounds (ends_sub D P) I
  rw [(outside I P).1,(outside I P).2,c] at b
  have z := o _ ((colour_le I P).trans c.le) (colour_size I P) _ _ b.1 b.2
  simp only [pEval,e,zero_sub] at z
  exact z


end Order16

end Sauer.Links
