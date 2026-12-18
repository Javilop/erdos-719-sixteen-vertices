import FiveZones
import PriceA14

/- Marked masks 256 through 511, table A14, class 1. -/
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

theorem bitsA14C1Z4 : zoneTest rowA14 false 2 1 4 = true := by decide +kernel

theorem bitsA14C1Z5 : zoneTest rowA14 false 2 1 5 = true := by decide +kernel

theorem bitsA14C1Z6 : zoneTest rowA14 false 2 1 6 = true := by decide +kernel

theorem bitsA14C1Z7 : zoneTest rowA14 false 2 1 7 = true := by decide +kernel


end Order16

end Sauer.Links
