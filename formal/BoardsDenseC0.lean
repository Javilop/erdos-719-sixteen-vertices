import MasksDenseC0L0
import MasksDenseC0L1
import MasksDenseC0L2
import MasksDenseC0L3

/- The 1024 masks with 0 marked points in the five-set, table Dense. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem checkedDenseC0 : GoodZone rowDense true 0 0 := by
  apply join_zones
  refine upto (m:=14) bitsDenseC0Z15 ?_
  refine upto (m:=13) bitsDenseC0Z14 ?_
  refine upto (m:=12) bitsDenseC0Z13 ?_
  refine upto (m:=11) bitsDenseC0Z12 ?_
  refine upto (m:=10) bitsDenseC0Z11 ?_
  refine upto (m:=9) bitsDenseC0Z10 ?_
  refine upto (m:=8) bitsDenseC0Z9 ?_
  refine upto (m:=7) bitsDenseC0Z8 ?_
  refine upto (m:=6) bitsDenseC0Z7 ?_
  refine upto (m:=5) bitsDenseC0Z6 ?_
  refine upto (m:=4) bitsDenseC0Z5 ?_
  refine upto (m:=3) bitsDenseC0Z4 ?_
  refine upto (m:=2) bitsDenseC0Z3 ?_
  refine upto (m:=1) bitsDenseC0Z2 ?_
  refine upto (m:=0) bitsDenseC0Z1 ?_
  exact at_zero bitsDenseC0Z0


end Order16

end Sauer.Links
