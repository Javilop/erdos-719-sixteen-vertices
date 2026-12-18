import DenseSixteen
import CheckedA16
import CheckedA15
import CheckedA14
import CheckedA13
import CheckedA12

/- The five tables rule out every possible critical profile. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem price_tables : AllFive := by
  intro b h
  have v : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases v with v|v|v|v|v <;> subst b
  · exact ⟨_,certificateA16⟩
  · exact ⟨_,certificateA15⟩
  · exact ⟨_,certificateA14⟩
  · exact ⟨_,certificateA13⟩
  · exact ⟨_,certificateA12⟩

theorem finite_inequality : FiniteBound := exclude_low_cost price_tables

theorem cost_sixteen (i : Inputs) (h : G.IsUniform 3) : Fifteen.costOK G :=
  numeric_sixteen i finite_inequality h


end Order16

end Sauer.Links
