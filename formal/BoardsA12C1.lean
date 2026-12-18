import MasksA12C1L0
import MasksA12C1L1
import MasksA12C1L2
import MasksA12C1L3

/- The 1024 masks with 1 marked points in the five-set, table A12. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem checkedA12C1 : GoodZone rowA12 false 4 1 := by
  apply join_zones
  refine upto (m:=14) bitsA12C1Z15 ?_
  refine upto (m:=13) bitsA12C1Z14 ?_
  refine upto (m:=12) bitsA12C1Z13 ?_
  refine upto (m:=11) bitsA12C1Z12 ?_
  refine upto (m:=10) bitsA12C1Z11 ?_
  refine upto (m:=9) bitsA12C1Z10 ?_
  refine upto (m:=8) bitsA12C1Z9 ?_
  refine upto (m:=7) bitsA12C1Z8 ?_
  refine upto (m:=6) bitsA12C1Z7 ?_
  refine upto (m:=5) bitsA12C1Z6 ?_
  refine upto (m:=4) bitsA12C1Z5 ?_
  refine upto (m:=3) bitsA12C1Z4 ?_
  refine upto (m:=2) bitsA12C1Z3 ?_
  refine upto (m:=1) bitsA12C1Z2 ?_
  refine upto (m:=0) bitsA12C1Z1 ?_
  exact at_zero bitsA12C1Z0


end Order16

end Sauer.Links
