import FiveZones
import PriceA15

/- Marked masks 768 through 1023, table A15, class 1. -/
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

theorem bitsA15C1Z12 : zoneTest rowA15 false 1 1 12 = true := by decide +kernel

theorem bitsA15C1Z13 : zoneTest rowA15 false 1 1 13 = true := by decide +kernel

theorem bitsA15C1Z14 : zoneTest rowA15 false 1 1 14 = true := by decide +kernel

theorem bitsA15C1Z15 : zoneTest rowA15 false 1 1 15 = true := by decide +kernel


end Order16

end Sauer.Links
