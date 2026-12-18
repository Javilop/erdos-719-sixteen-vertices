import FiveLocal

/- The fixed board and the two colours of its points. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def board : Row := {0,1,2,3,4}
def flags (b j : ℕ) : Row := (({0,1,2,3} : Row).filter (fun x => x.val < j)) ∪
  (({5,6,7,8} : Row).filter (fun x => x.val < 5 + (b-j)))

def onBoard (w : Prices) (d : Bool) (b j : ℕ) (D : Fam) : Bool :=
  if clean (flags b j) board D then decide (w.g j ≤ localScore w.toRates d b (flags b j) board D)
  else true

def allPatterns := (board.powersetCard 3).powerset

theorem board_size : board.card = 5 := by decide +kernel

theorem flag_sizes {b j : ℕ} (u : b ≤ 4) (v : j ≤ b) :
    (flags b j).card = b ∧ colour (flags b j) board = j := by
  have t : through (fun i => through (fun y =>
      decide ((flags i y).card = i ∧ colour (flags i y) board = y)) i) 4 = true := by
    decide +kernel
  have r := through_ok t u
  exact of_decide_eq_true (through_ok r v)


end Order16

end Sauer.Links
