import MasksA13C1L0
import MasksA13C1L1
import MasksA13C1L2
import MasksA13C1L3

/- The 1024 masks with 1 marked points in the five-set, table A13. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem checkedA13C1 : GoodZone rowA13 false 3 1 := by
  apply join_zones
  refine upto (m:=14) bitsA13C1Z15 ?_
  refine upto (m:=13) bitsA13C1Z14 ?_
  refine upto (m:=12) bitsA13C1Z13 ?_
  refine upto (m:=11) bitsA13C1Z12 ?_
  refine upto (m:=10) bitsA13C1Z11 ?_
  refine upto (m:=9) bitsA13C1Z10 ?_
  refine upto (m:=8) bitsA13C1Z9 ?_
  refine upto (m:=7) bitsA13C1Z8 ?_
  refine upto (m:=6) bitsA13C1Z7 ?_
  refine upto (m:=5) bitsA13C1Z6 ?_
  refine upto (m:=4) bitsA13C1Z5 ?_
  refine upto (m:=3) bitsA13C1Z4 ?_
  refine upto (m:=2) bitsA13C1Z3 ?_
  refine upto (m:=1) bitsA13C1Z2 ?_
  refine upto (m:=0) bitsA13C1Z1 ?_
  exact at_zero bitsA13C1Z0


end Order16

end Sauer.Links
