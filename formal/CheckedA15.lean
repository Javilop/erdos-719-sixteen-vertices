import FacesA15
import StarsA15
import BoardsA15C0
import BoardsA15C1

/- Bundled certificate for table A15. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem boardA15 : GP rowA15 false 1 := by
  apply tests_five (by decide : 1 ≤ 4)
  change ∀ j ≤ 1, GoodZone rowA15 false 1 j
  refine upto (m:=0) checkedA15C1 ?_
  exact at_zero checkedA15C0

theorem certificateA15 : Certificate rowA15 false 1 :=
  ⟨highA15,boardA15,vertA15,pairA15,missingA15,presentA15,blockA15⟩


end Order16

end Sauer.Links
