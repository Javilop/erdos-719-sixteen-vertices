import PriceA14

/- Face and tetrahedron bounds at A14. -/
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

theorem missingA14 : TM rowA14 :=
  by_missing (by decide +kernel)

theorem presentA14 : TG rowA14 :=
  by_present (by decide +kernel)

theorem blockA14 : FP rowA14 :=
  by_block (by decide +kernel)

theorem spreadA14 : SpreadLaw rowA14.spread :=
  by_spread (by decide +kernel)

theorem highA14 : Sufficient rowA14 false 2 :=
  ⟨spreadA14,by decide +kernel⟩


end Order16

end Sauer.Links
