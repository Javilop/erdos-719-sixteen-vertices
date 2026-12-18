import MasksA16C0L0
import MasksA16C0L1
import MasksA16C0L2
import MasksA16C0L3

/- The 1024 masks with 0 marked points in the five-set, table A16. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem checkedA16C0 : GoodZone rowA16 false 0 0 := by
  apply join_zones
  refine upto (m:=14) bitsA16C0Z15 ?_
  refine upto (m:=13) bitsA16C0Z14 ?_
  refine upto (m:=12) bitsA16C0Z13 ?_
  refine upto (m:=11) bitsA16C0Z12 ?_
  refine upto (m:=10) bitsA16C0Z11 ?_
  refine upto (m:=9) bitsA16C0Z10 ?_
  refine upto (m:=8) bitsA16C0Z9 ?_
  refine upto (m:=7) bitsA16C0Z8 ?_
  refine upto (m:=6) bitsA16C0Z7 ?_
  refine upto (m:=5) bitsA16C0Z6 ?_
  refine upto (m:=4) bitsA16C0Z5 ?_
  refine upto (m:=3) bitsA16C0Z4 ?_
  refine upto (m:=2) bitsA16C0Z3 ?_
  refine upto (m:=1) bitsA16C0Z2 ?_
  refine upto (m:=0) bitsA16C0Z1 ?_
  exact at_zero bitsA16C0Z0


end Order16

end Sauer.Links
