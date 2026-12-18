import FacesA14
import StarsA14
import BoardsA14C0
import BoardsA14C1
import BoardsA14C2

/- Bundled certificate for table A14. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem boardA14 : GP rowA14 false 2 := by
  apply tests_five (by decide : 2 ≤ 4)
  change ∀ j ≤ 2, GoodZone rowA14 false 2 j
  refine upto (m:=1) checkedA14C2 ?_
  refine upto (m:=0) checkedA14C1 ?_
  exact at_zero checkedA14C0

theorem certificateA14 : Certificate rowA14 false 2 :=
  ⟨highA14,boardA14,vertA14,pairA14,missingA14,presentA14,blockA14⟩


end Order16

end Sauer.Links
