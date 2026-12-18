import FiveZones
import PriceA12

/- Marked masks 768 through 1023, table A12, class 2. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem bitsA12C2Z12 : zoneTest rowA12 false 4 2 12 = true := by decide +kernel

theorem bitsA12C2Z13 : zoneTest rowA12 false 4 2 13 = true := by decide +kernel

theorem bitsA12C2Z14 : zoneTest rowA12 false 4 2 14 = true := by decide +kernel

theorem bitsA12C2Z15 : zoneTest rowA12 false 4 2 15 = true := by decide +kernel


end Order16

end Sauer.Links
