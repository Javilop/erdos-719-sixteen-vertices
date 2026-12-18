import PriceA12

/- Face and tetrahedron bounds at A12. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem missingA12 : TM rowA12 :=
  by_missing (by decide +kernel)

theorem presentA12 : TG rowA12 :=
  by_present (by decide +kernel)

theorem blockA12 : FP rowA12 :=
  by_block (by decide +kernel)

theorem spreadA12 : SpreadLaw rowA12.spread :=
  by_spread (by decide +kernel)

theorem highA12 : Sufficient rowA12 false 4 :=
  ⟨spreadA12,by decide +kernel⟩


end Order16

end Sauer.Links
