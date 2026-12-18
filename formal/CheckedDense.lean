import FacesDense
import StarsDense
import BoardsDenseC0

/- Bundled certificate for table Dense. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem boardDense : GP rowDense true 0 := by
  apply tests_five (by decide : 0 ≤ 4)
  change ∀ j ≤ 0, GoodZone rowDense true 0 j
  exact at_zero checkedDenseC0

theorem certificateDense : Certificate rowDense true 0 :=
  ⟨highDense,boardDense,vertDense,pairDense,missingDense,presentDense,blockDense⟩


end Order16

end Sauer.Links
