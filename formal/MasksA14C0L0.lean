import FiveZones
import PriceA14

/- Marked masks 0 through 255, table A14, class 0. -/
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

theorem bitsA14C0Z0 : zoneTest rowA14 false 2 0 0 = true := by decide +kernel

theorem bitsA14C0Z1 : zoneTest rowA14 false 2 0 1 = true := by decide +kernel

theorem bitsA14C0Z2 : zoneTest rowA14 false 2 0 2 = true := by decide +kernel

theorem bitsA14C0Z3 : zoneTest rowA14 false 2 0 3 = true := by decide +kernel


end Order16

end Sauer.Links
