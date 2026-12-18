import FacesA16
import StarsA16
import BoardsA16C0

/- Bundled certificate for table A16. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem boardA16 : GP rowA16 false 0 := by
  apply tests_five (by decide : 0 ≤ 4)
  change ∀ j ≤ 0, GoodZone rowA16 false 0 j
  exact at_zero checkedA16C0

theorem certificateA16 : Certificate rowA16 false 0 :=
  ⟨highA16,boardA16,vertA16,pairA16,missingA16,presentA16,blockA16⟩


end Order16

end Sauer.Links
