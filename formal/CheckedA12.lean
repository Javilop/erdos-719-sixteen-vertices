import FacesA12
import StarsA12
import BoardsA12C0
import BoardsA12C1
import BoardsA12C2
import BoardsA12C3
import BoardsA12C4

/- Bundled certificate for table A12. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem boardA12 : GP rowA12 false 4 := by
  apply tests_five (by decide : 4 ≤ 4)
  change ∀ j ≤ 4, GoodZone rowA12 false 4 j
  refine upto (m:=3) checkedA12C4 ?_
  refine upto (m:=2) checkedA12C3 ?_
  refine upto (m:=1) checkedA12C2 ?_
  refine upto (m:=0) checkedA12C1 ?_
  exact at_zero checkedA12C0

theorem certificateA12 : Certificate rowA12 false 4 :=
  ⟨highA12,boardA12,vertA12,pairA12,missingA12,presentA12,blockA12⟩


end Order16

end Sauer.Links
