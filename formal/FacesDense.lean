import PriceDense

/- Face and tetrahedron bounds at Dense. -/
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

theorem missingDense : TM rowDense :=
  by_missing (by decide +kernel)

theorem presentDense : TG rowDense :=
  by_present (by decide +kernel)

theorem blockDense : FP rowDense :=
  by_block (by decide +kernel)

theorem spreadDense : SpreadLaw rowDense.spread :=
  by_spread (by decide +kernel)

theorem highDense : Sufficient rowDense true 0 :=
  ⟨spreadDense,by decide +kernel⟩


end Order16

end Sauer.Links
