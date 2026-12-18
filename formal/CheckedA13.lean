import FacesA13
import StarsA13
import BoardsA13C0
import BoardsA13C1
import BoardsA13C2
import BoardsA13C3

/- Bundled certificate for table A13. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem boardA13 : GP rowA13 false 3 := by
  apply tests_five (by decide : 3 ≤ 4)
  change ∀ j ≤ 3, GoodZone rowA13 false 3 j
  refine upto (m:=2) checkedA13C3 ?_
  refine upto (m:=1) checkedA13C2 ?_
  refine upto (m:=0) checkedA13C1 ?_
  exact at_zero checkedA13C0

theorem certificateA13 : Certificate rowA13 false 3 :=
  ⟨highA13,boardA13,vertA13,pairA13,missingA13,presentA13,blockA13⟩


end Order16

end Sauer.Links
