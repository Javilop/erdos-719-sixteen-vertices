import PriceA15

/- Face and tetrahedron bounds at A15. -/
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

theorem missingA15 : TM rowA15 :=
  by_missing (by decide +kernel)

theorem presentA15 : TG rowA15 :=
  by_present (by decide +kernel)

theorem blockA15 : FP rowA15 :=
  by_block (by decide +kernel)

theorem spreadA15 : SpreadLaw rowA15.spread :=
  by_spread (by decide +kernel)

theorem highA15 : Sufficient rowA15 false 1 :=
  ⟨spreadA15,by decide +kernel⟩


end Order16

end Sauer.Links
