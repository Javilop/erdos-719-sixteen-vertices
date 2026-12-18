import FiveBoard

/- Every family on the fixed board has a ten-bit representation. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def cell0 : Row := {0,1,2}
def cell1 : Row := {0,1,3}
def cell2 : Row := {0,1,4}
def cell3 : Row := {0,2,3}
def cell4 : Row := {0,2,4}
def cell5 : Row := {0,3,4}
def cell6 : Row := {1,2,3}
def cell7 : Row := {1,2,4}
def cell8 : Row := {1,3,4}
def cell9 : Row := {2,3,4}

def cells : List Row := [cell0,cell1,cell2,cell3,cell4,cell5,cell6,cell7,cell8,cell9]

def readMask : List Row → ℕ → Fam
  | [],_ => ∅
  | T::s,m =>
    let B := readMask s (m / 2)
    if m%2 = 1 then insert T B else B

theorem read_exists (s : List Row) (D : Fam) (h : ∀ T ∈ D, T ∈ s) :
    ∃ m < 2 ^ s.length, readMask s m = D := by
  induction s generalizing D with
  | nil =>
    have : D = ∅ := eq_empty_iff_forall_notMem.mpr fun T t => List.not_mem_nil (h T t)
    exact ⟨0,by simp,by rw [this,readMask]⟩
  | cons T s ih =>
    have z : ∀ X ∈ D.erase T, X ∈ s := by
      intro X x
      exact (List.mem_cons.mp (h X (mem_erase.mp x).2)).resolve_left (mem_erase.mp x).1
    obtain ⟨m,r,e⟩ := ih (D.erase T) z
    by_cases t : T ∈ D
    · refine ⟨2*m+1,?_,?_⟩
      · rw [List.length_cons,pow_succ]; omega
      rw [readMask,show (2*m+1)/2 = m by omega,show (2*m+1)%2 = 1 by omega,e,if_pos rfl,
        insert_erase t]
    · refine ⟨2*m,?_,?_⟩
      · rw [List.length_cons,pow_succ]; omega
      rw [readMask,show 2*m/2 = m by omega,show 2*m%2 = 0 by omega,e,if_neg (by decide),
        erase_eq_of_notMem t]

theorem board_patterns (h : D ⊆ board.powersetCard 3) : ∃ m < 1024, readMask cells m = D := by
  have e : board.powersetCard 3 = cells.toFinset := by decide +kernel
  exact read_exists cells D (fun T t => List.mem_toFinset.mp (e ▸ h t))


end Order16

end Sauer.Links
