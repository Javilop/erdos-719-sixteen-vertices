import CheckedDense

/- The packing inequality on sixteen points, without external hypotheses. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem density_sixteen (G : Fam) (u : G.IsUniform 3) :
    13 * G.card ≤ 25 * nup (simplices G 3) + 4787 :=
  dense_inequality certificateDense u

theorem thirty_one_packed :
    ∀ H : Finset (Finset (Fin 16)), H.IsUniform 3 → 426 ≤ H.card →
      ∃ M ⊆ simplices H 3, Packed M ∧ 31 ≤ M.card := by
  intro H h e
  obtain ⟨M,q⟩ := pack_exists (simplices H 3)
  exact ⟨M,q.1,q.2.1,(max_nup q) ▸ dense_31 certificateDense h e⟩


end Order16

end Sauer.Links
