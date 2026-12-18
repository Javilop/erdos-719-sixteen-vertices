import FiveCounts

/- List evaluation of the marked five-set tests with a soundness proof. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def emptyN (m : ℕ) : ℕ := (quadRows.map fun Q => if rowN Q m = 0 then 1 else 0).sum

theorem emptyN_eq (m : ℕ) : (blanks (readMask cells m) board).card = emptyN m := by
  rw [blanks,card_filter,quad_sum]
  simp only [rowN_eq,emptyN]

def acceptable (I : Row) (m : ℕ) : Bool :=
  quadRows.all fun Q => decide (rowN Q m ≠ 0) || decide (Disjoint Q I)

theorem acceptable_ok (I : Row) (m : ℕ) :
    clean I board (readMask cells m) ↔ acceptable I m = true := by
  simp only [clean,blanks,mem_filter,rowN_eq,acceptable,List.all_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,←quads_complete,List.mem_toFinset]
  constructor
  · intro h Q q
    exact or_iff_not_imp_left.mpr fun p => h Q ⟨q,not_not.mp p⟩
  · intro h Q q
    exact (h Q q.1).resolve_left fun b => b q.2

def stepBoard (w : Rates) (b : ℕ) (I : Row) (m : ℕ) : ℤ :=
  (quadRows.map fun Q => stepFee b (colour I board) (colour I Q) *
      w.step (colour I Q) (rowN Q m)).sum

def armBoard (w : Rates) (I : Row) (m : ℕ) : ℤ :=
  selected (fun T => ∑ P ∈ T.powersetCard 1, w.arm (colour I P) (tag I P T)) cells m

def fanBoard (w : Rates) (I : Row) (m : ℕ) : ℤ :=
  selected (fun T => selected (fun Q => starRatio T Q * fan I w.star T Q) cells m) cells m

def scoreBoard (w : Rates) (d : Bool) (b : ℕ) (I : Row) (m : ℕ) : ℤ :=
  let z := emptyN m
  let k := selected (fun _ => 1 : Row → ℕ) cells m
  unitCost d * k + w.block*z + w.twin*twice z + w.cross*(2*((z:ℤ)*k)) +
    stepBoard w b I m + armBoard w I m + fanBoard w I m + pairBoard w.pair I m

theorem score_eq (w : Rates) (d : Bool) (b : ℕ) (I : Row) (m : ℕ) :
    localScore w d b I board (readMask cells m) = scoreBoard w d b I m := by
  simp only [localScore,emptyN_eq,count_bits,localStep,arms,fans,pair_board_eq,
    selected_sum cells_unique,quad_sum,rowN_eq,scoreBoard,stepBoard,armBoard,fanBoard]

def testCell (w : Prices) (d : Bool) (b j m : ℕ) : Bool :=
  let I := flags b j
  !acceptable I m || decide (w.g j ≤ scoreBoard w.toRates d b I m)

theorem tests_five {w : Prices} {d : Bool} {b : ℕ} (u : b ≤ 4)
    (checks : ∀ j ≤ b, ∀ m < 1024, testCell w d b j m = true) : GP w d b := by
  apply standard_board u
  apply board_from_masks
  intro j l m t
  rw [onBoard,score_eq]
  split
  next h =>
    have z := checks _ l _ t
    simpa only [testCell,(acceptable_ok _ _).mp h,Bool.not_true,Bool.false_or] using z
  next => rfl


end Order16

end Sauer.Links
