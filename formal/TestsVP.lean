import Tests16

/- Two bounded searches for the point and pair inequalities. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def testVertex (w : Prices) (d : Bool) (b c : ℕ) :=
  let u := 16-b-(1-c)
  let v := b-c
  let z := cap d c
  through (fun i => through (fun j => through (fun k =>
    decide (w.v c ≤ vEval w.toRates c i j k)) (min (v.choose 2) (z-i-j)))
      (min (u*v) (z-i))) (min (u.choose 2) z)

theorem by_vertex {w : Prices} {d : Bool} {b : ℕ}
    (h : through (testVertex w d b) (min 1 b) = true) : VP w d b := by
  intro c l m i j k x y z t
  have a := through_ok h (le_min l m)
  unfold testVertex at a
  have h1 := through_ok a (le_min x (by omega))
  have h2 := through_ok h1 (le_min y (by omega))
  have h3 := through_ok h2 (le_min z (by omega))
  exact of_decide_eq_true h3

def testPair (w : Prices) (b r : ℕ) :=
  through (fun x => through (fun y =>
    decide (w.p r ≤ pEval w.toRates b r x y)) (b-r)) (16-b-(2-r))

theorem by_pair {w : Prices} {b : ℕ}
    (h : through (testPair w b) (min 2 b) = true) : PP w b := by
  intro r l m x y i j
  have a := through_ok h (le_min l m)
  unfold testPair at a
  have h1 := through_ok a i
  exact of_decide_eq_true (through_ok h1 j)


end Order16

end Sauer.Links
