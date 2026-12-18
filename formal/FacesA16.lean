import PriceA16

/- Face and tetrahedron bounds at A16. -/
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

theorem missingA16 : TM rowA16 :=
  by_missing (by decide +kernel)

theorem presentA16 : TG rowA16 :=
  by_present (by decide +kernel)

theorem blockA16 : FP rowA16 :=
  by_block (by decide +kernel)

theorem spreadA16 : SpreadLaw rowA16.spread :=
  by_spread (by decide +kernel)

theorem highA16 : Sufficient rowA16 false 0 :=
  ⟨spreadA16,by decide +kernel⟩


end Order16

end Sauer.Links
