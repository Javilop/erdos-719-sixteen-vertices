import PriceDense
import TestsVP

/- Point and pair bounds at Dense. -/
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

theorem vertDense : VP rowDense true 0 :=
  by_vertex (by decide +kernel)

theorem pairDense : PP rowDense 0 :=
  by_pair (by decide +kernel)


end Order16

end Sauer.Links
