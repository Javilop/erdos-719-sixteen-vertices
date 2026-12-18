import Certified16

/- Boolean checks with a kernel-checked soundness theorem for each profile. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


/-- Trusted kernel reduction of a conjunction from zero to the given bound. -/
def through (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n+1 => p (n+1) && through p n

theorem through_ok {p : ℕ → Bool} (o : through p n = true) (b : k ≤ n) : p k = true := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact o
  | succ n ih =>
    rw [through,Bool.and_eq_true] at o
    by_cases q : k = n+1
    · exact q.symm ▸ o.1
    exact ih o.2 (by omega)

def testMissing (w : Prices) (k : ℕ) :=
  through (fun j => through (fun i => (i == 0) || decide (w.t ≤ tMiss w.toRates i j k)) j) k

def testPresent (w : Prices) (k : ℕ) :=
  through (fun j => through (fun i => through (fun c =>
    decide (c+(i+(j+k)) < 13) || decide (w.t ≤ tGive w.toRates i j k c)) (13-k)) j) k

def testBlock (w : Prices) (l : ℕ) :=
  through (fun k => through (fun j => through (fun i =>
    (i == 0) || decide (w.f ≤ fEval w.toRates i j k l)) j) k) l

theorem by_missing {w : Prices} (h : through (testMissing w) 14 = true) : TM w := by
  intro i j k p q t u
  have l := through_ok h u
  unfold testMissing at l
  have m := through_ok l t
  have b := through_ok m q
  simpa only [beq_eq_false_iff_ne.mpr (by omega : i ≠ 0),Bool.false_or,decide_eq_true_eq] using b

theorem by_present {w : Prices} (h : through (testPresent w) 13 = true) : TG w := by
  intro i j k c p q t u
  have z := through_ok h (by omega : k ≤ 13)
  unfold testPresent at z
  have y := through_ok z q
  have x := through_ok y p
  have b := through_ok x (by omega : c ≤ 13-k)
  simpa only [decide_eq_false (not_lt.mpr t),Bool.false_or,decide_eq_true_eq] using b

theorem by_block {w : Prices} (h : through (testBlock w) 13 = true) : FP w := by
  intro i j k l a b c d e
  have z := through_ok h e
  unfold testBlock at z
  have y := through_ok z d
  have x := through_ok y c
  have p := through_ok x b
  simpa only [beq_eq_false_iff_ne.mpr (by omega : i ≠ 0),Bool.false_or,decide_eq_true_eq] using p

def testSpread (w : Prices) (c : ℕ) :=
  (c == 0) || (decide (w.spread c (13-c) = 0) && through
     (fun y => through (fun x => decide (w.spread c y ≤ w.spread c x)) y) 13)

theorem by_spread {w : Prices} (h : through (testSpread w) 13 = true) : SpreadLaw w.spread := by
  intro c a b
  have q := through_ok h b
  simp only [testSpread,beq_eq_false_iff_ne.mpr (by omega : c ≠ 0),
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at q
  refine ⟨q.1,?_⟩
  intro x y i j
  have l := through_ok q.2 j
  exact of_decide_eq_true (through_ok l i)


end Order16

end Sauer.Links
