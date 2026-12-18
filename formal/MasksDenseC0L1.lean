import FiveZones
import PriceDense

/- Marked masks 256 through 511, table Dense, class 0. -/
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

theorem bitsDenseC0Z4 : zoneTest rowDense true 0 0 4 = true := by decide +kernel

theorem bitsDenseC0Z5 : zoneTest rowDense true 0 0 5 = true := by decide +kernel

theorem bitsDenseC0Z6 : zoneTest rowDense true 0 0 6 = true := by decide +kernel

theorem bitsDenseC0Z7 : zoneTest rowDense true 0 0 7 = true := by decide +kernel


end Order16

end Sauer.Links
