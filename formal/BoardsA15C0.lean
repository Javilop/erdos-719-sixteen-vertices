import MasksA15C0L0
import MasksA15C0L1
import MasksA15C0L2
import MasksA15C0L3

/- The 1024 masks with 0 marked points in the five-set, table A15. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem checkedA15C0 : GoodZone rowA15 false 1 0 := by
  apply join_zones
  refine upto (m:=14) bitsA15C0Z15 ?_
  refine upto (m:=13) bitsA15C0Z14 ?_
  refine upto (m:=12) bitsA15C0Z13 ?_
  refine upto (m:=11) bitsA15C0Z12 ?_
  refine upto (m:=10) bitsA15C0Z11 ?_
  refine upto (m:=9) bitsA15C0Z10 ?_
  refine upto (m:=8) bitsA15C0Z9 ?_
  refine upto (m:=7) bitsA15C0Z8 ?_
  refine upto (m:=6) bitsA15C0Z7 ?_
  refine upto (m:=5) bitsA15C0Z6 ?_
  refine upto (m:=4) bitsA15C0Z5 ?_
  refine upto (m:=3) bitsA15C0Z4 ?_
  refine upto (m:=2) bitsA15C0Z3 ?_
  refine upto (m:=1) bitsA15C0Z2 ?_
  refine upto (m:=0) bitsA15C0Z1 ?_
  exact at_zero bitsA15C0Z0


end Order16

end Sauer.Links
