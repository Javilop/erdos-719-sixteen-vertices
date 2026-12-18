import MasksA14C2L0
import MasksA14C2L1
import MasksA14C2L2
import MasksA14C2L3

/- The 1024 masks with 2 marked points in the five-set, table A14. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem checkedA14C2 : GoodZone rowA14 false 2 2 := by
  apply join_zones
  refine upto (m:=14) bitsA14C2Z15 ?_
  refine upto (m:=13) bitsA14C2Z14 ?_
  refine upto (m:=12) bitsA14C2Z13 ?_
  refine upto (m:=11) bitsA14C2Z12 ?_
  refine upto (m:=10) bitsA14C2Z11 ?_
  refine upto (m:=9) bitsA14C2Z10 ?_
  refine upto (m:=8) bitsA14C2Z9 ?_
  refine upto (m:=7) bitsA14C2Z8 ?_
  refine upto (m:=6) bitsA14C2Z7 ?_
  refine upto (m:=5) bitsA14C2Z6 ?_
  refine upto (m:=4) bitsA14C2Z5 ?_
  refine upto (m:=3) bitsA14C2Z4 ?_
  refine upto (m:=2) bitsA14C2Z3 ?_
  refine upto (m:=1) bitsA14C2Z2 ?_
  refine upto (m:=0) bitsA14C2Z1 ?_
  exact at_zero bitsA14C2Z0


end Order16

end Sauer.Links
