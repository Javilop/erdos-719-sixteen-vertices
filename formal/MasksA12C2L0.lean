import FiveZones
import PriceA12

/- Marked masks 0 through 255, table A12, class 2. -/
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

theorem bitsA12C2Z0 : zoneTest rowA12 false 4 2 0 = true := by decide +kernel

theorem bitsA12C2Z1 : zoneTest rowA12 false 4 2 1 = true := by decide +kernel

theorem bitsA12C2Z2 : zoneTest rowA12 false 4 2 2 = true := by decide +kernel

theorem bitsA12C2Z3 : zoneTest rowA12 false 4 2 3 = true := by decide +kernel


end Order16

end Sauer.Links
