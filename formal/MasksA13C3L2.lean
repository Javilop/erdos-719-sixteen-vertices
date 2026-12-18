import FiveZones
import PriceA13

/- Marked masks 512 through 767, table A13, class 3. -/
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

theorem bitsA13C3Z8 : zoneTest rowA13 false 3 3 8 = true := by decide +kernel

theorem bitsA13C3Z9 : zoneTest rowA13 false 3 3 9 = true := by decide +kernel

theorem bitsA13C3Z10 : zoneTest rowA13 false 3 3 10 = true := by decide +kernel

theorem bitsA13C3Z11 : zoneTest rowA13 false 3 3 11 = true := by decide +kernel


end Order16

end Sauer.Links
