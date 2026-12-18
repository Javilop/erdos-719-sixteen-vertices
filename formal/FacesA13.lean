import PriceA13

/- Face and tetrahedron bounds at A13. -/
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

theorem missingA13 : TM rowA13 :=
  by_missing (by decide +kernel)

theorem presentA13 : TG rowA13 :=
  by_present (by decide +kernel)

theorem blockA13 : FP rowA13 :=
  by_block (by decide +kernel)

theorem spreadA13 : SpreadLaw rowA13.spread :=
  by_spread (by decide +kernel)

theorem highA13 : Sufficient rowA13 false 3 :=
  ⟨spreadA13,by decide +kernel⟩


end Order16

end Sauer.Links
