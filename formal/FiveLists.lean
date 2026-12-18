import FiveReduce

/- Verified list sums for the three layers of the board. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def edgeRows : List Row := [{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}]
def quadRows : List Row := [{1,2,3,4},{0,2,3,4},{0,1,3,4},{0,1,2,4},{0,1,2,3}]

theorem cells_complete : cells.toFinset = board.powersetCard 3 := by decide +kernel
theorem cells_unique : cells.Nodup := by decide +kernel
theorem edges_complete : edgeRows.toFinset = board.powersetCard 2 := by decide +kernel
theorem edges_unique : edgeRows.Nodup := by decide +kernel
theorem quads_complete : quadRows.toFinset = board.powersetCard 4 := by decide +kernel
theorem quads_unique : quadRows.Nodup := by decide +kernel

variable {m : ℕ} {S : List Row}

theorem mask_mem (a : T ∈ readMask S m) : T ∈ S := by
  induction S generalizing m with
  | nil => simp [readMask] at a
  | cons X s ih =>
    rw [readMask] at a
    by_cases c : m%2 = 1
    · simp only [c,if_true,mem_insert] at a
      exact List.mem_cons.mpr (a.imp_right ih)
    · simp only [c,if_false] at a
      exact List.mem_cons_of_mem _ (ih a)

theorem mask_inside (m : ℕ) : readMask cells m ⊆ board.powersetCard 3 := by
  rw [←cells_complete]
  exact fun _ t => List.mem_toFinset.mpr (mask_mem t)

def selected {β : Type} [Add β] [Zero β] (f : Row → β) : List Row → ℕ → β
  | [],_ => 0
  | T::s,m =>
    let tail := selected f s (m / 2)
    if m%2 = 1 then f T + tail else tail

theorem selected_sum {β : Type} [AddCommMonoid β] (h : S.Nodup) (m : ℕ) (f : Row → β) :
    (∑ T ∈ readMask S m, f T) = selected f S m := by
  induction S generalizing m with
  | nil => rw [readMask,selected,sum_empty]
  | cons T s ih =>
    obtain ⟨q,r⟩ := List.nodup_cons.mp h
    have z : T ∉ readMask s (m/2) := fun j => q (mask_mem j)
    by_cases c : m%2 = 1
    · simp only [readMask,selected,c,if_true,sum_insert z,ih r]
    · simp only [readMask,selected,c,if_false,ih r]

theorem list_sum {β : Type} [AddCommMonoid β] (h : S.Nodup) (f : Row → β) :
    (∑ T ∈ S.toFinset, f T) = (S.map f).sum := by
  induction S with
  | nil => simp
  | cons T s ih =>
    obtain ⟨q,r⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,sum_insert (by simpa using q),List.map_cons,List.sum_cons,ih r]

theorem count_bits (m : ℕ) :
    (readMask cells m).card = selected (fun _ => 1) cells m := by
  rw [←selected_sum cells_unique]
  simp

theorem selected_count (m : ℕ) (p : Row → Prop) [DecidablePred p] :
    ((readMask cells m).filter p).card =
      selected (fun T => if p T then 1 else 0) cells m := by
  rw [←selected_sum cells_unique,card_filter]

theorem quad_sum {β : Type} [AddCommMonoid β] (f : Row → β) :
    (∑ T ∈ board.powersetCard 4, f T) = (quadRows.map f).sum := by
  rw [←quads_complete,list_sum quads_unique]

theorem edge_sum (f : Row → ℤ) :
    (∑ T ∈ board.powersetCard 2, f T) = (edgeRows.map f).sum := by
  rw [←edges_complete,list_sum edges_unique]


end Order16

end Sauer.Links
