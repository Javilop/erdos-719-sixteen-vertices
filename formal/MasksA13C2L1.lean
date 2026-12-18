import FiveZones
import PriceA13

/- Marked masks 256 through 511, table A13, class 2. -/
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

theorem bitsA13C2Z4 : zoneTest rowA13 false 3 2 4 = true := by decide +kernel

theorem bitsA13C2Z5 : zoneTest rowA13 false 3 2 5 = true := by decide +kernel

theorem bitsA13C2Z6 : zoneTest rowA13 false 3 2 6 = true := by decide +kernel

theorem bitsA13C2Z7 : zoneTest rowA13 false 3 2 7 = true := by decide +kernel


end Order16

end Sauer.Links
