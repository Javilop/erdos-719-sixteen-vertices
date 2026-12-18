import FiveEval

/- Sixteen disjoint intervals cover all the board masks. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def zoneTest (w : Prices) (d : Bool) (b j k : ℕ) :=
  through (fun i => testCell w d b j (64*k+i)) 63

def GoodZone (w : Prices) (d : Bool) (b j : ℕ) : Prop :=
  ∀ m < 1024, testCell w d b j m = true

theorem join_zones {w : Prices} {d : Bool} {b j : ℕ}
    (h : ∀ k ≤ 15, zoneTest w d b j k = true) : GoodZone w d b j := by
  intro m u
  have t := h (m/64) (by omega)
  rw [zoneTest] at t
  have v := through_ok t (by omega : m%64 ≤ 63)
  rwa [Nat.div_add_mod] at v

theorem upto {f : ℕ → Prop} {m : ℕ} (a : f (m+1)) (h : ∀ q ≤ m, f q) :
    ∀ q ≤ m+1, f q := by
  intro q l
  rcases Nat.eq_or_lt_of_le l with e|b
  · exact e.symm ▸ a
  exact h _ (Nat.le_of_lt_succ b)

theorem at_zero {f : ℕ → Prop} (a : f 0) : ∀ q ≤ 0, f q :=
  fun _ h => (Nat.eq_zero_of_le_zero h).symm ▸ a


end Order16

end Sauer.Links
