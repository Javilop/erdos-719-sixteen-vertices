import OneDraw

/- Enumerating three or four points by a prescribed integer label. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
variable {A : Finset α} {x y z t : α}

theorem order3 (sz : A.card = 3) (g : α → ℕ) :
    ∃ x y z, ({z,y,x} : Finset α) = A ∧ g z ≤ g y ∧ g y ≤ g x := by
  obtain ⟨z,a,m⟩ := exists_min_image A g (card_pos.mp (by omega))
  have b : (A.erase z).card = 2 := by rw [card_erase_of_mem a,sz]
  obtain ⟨y,c,n⟩ := exists_min_image (A.erase z) g (card_pos.mp (by omega))
  obtain ⟨x,h⟩ := card_eq_one.mp
    (show ((A.erase z).erase y).card = 1 by rw [card_erase_of_mem c,b])
  have d : x ∈ (A.erase z).erase y := h.symm ▸ mem_singleton_self _
  refine ⟨x,y,z,?_,m _ (mem_erase.mp c).2,n _ (mem_erase.mp d).2⟩
  rw [←h,insert_erase c,insert_erase a]

theorem order4 (sz : A.card = 4) (g : α → ℕ) :
    ∃ x y z t, ({t,z,y,x} : Finset α) = A ∧ g t ≤ g z ∧ g z ≤ g y ∧ g y ≤ g x := by
  obtain ⟨t,a,m⟩ := exists_min_image A g (card_pos.mp (by omega))
  have b : (A.erase t).card = 3 := by rw [card_erase_of_mem a,sz]
  obtain ⟨x,y,z,h,k⟩ := order3 b g
  have q : z ∈ A.erase t := h ▸ mem_insert_self _ _
  refine ⟨x,y,z,t,?_,m _ (mem_erase.mp q).2,k⟩
  rw [h,insert_erase a]

theorem distinct4 (sz : A.card = 4) (eq : ({t,z,y,x} : Finset α) = A) :
    t ∉ ({z,y,x} : Finset α) ∧ z ∉ ({y,x} : Finset α) ∧ y ≠ x := by
  rw [←eq] at sz
  have b := card_insert_le t ({z,y,x} : Finset α)
  have c := card_insert_le z ({y,x} : Finset α)
  have d := card_insert_le y ({x} : Finset α)
  rw [card_singleton] at d
  have h : ({z,y,x} : Finset α).card = 3 := by omega
  have p : ({y,x} : Finset α).card = 2 := by omega
  refine ⟨?_,?_,?_⟩
  · intro j; rw [insert_eq_of_mem j] at sz; omega
  · intro j; rw [insert_eq_of_mem j] at h; omega
  · rintro rfl; simp at p

end Order16

end Sauer.Links
