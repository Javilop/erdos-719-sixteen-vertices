import FiveLists

/- Intersection and endpoint statistics from the ten bits. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem local_ends_global (s : D ⊆ board.powersetCard 3) (P : Row) :
    localEnds board D P = ends D P := by
  ext x
  rw [localEnds,mem_filter,mem_sdiff,in_ends]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,
    fun h => ⟨⟨(mem_powersetCard.mp (s h.2)).1 (mem_insert_self _ _),h.1⟩,h.2⟩⟩

theorem marked_ends (s : Uniform 3 D) (I : Row) (p : P.card = 2) :
    ((ends D P) ∩ I).card = (D.filter (fun T => P ⊆ T ∧ tag I P T = 1)).card := by
  apply card_bij (fun x _ => insert x P)
  · intro x a
    obtain ⟨e,g⟩ := mem_inter.mp a
    obtain ⟨n,k⟩ := in_ends.mp e
    have q : (insert x P) \ P = {x} := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_singleton]
      exact ⟨fun h => h.1.resolve_right h.2, fun t => ⟨Or.inl t,t.symm ▸ n⟩⟩
    refine mem_filter.mpr ⟨k,subset_insert _ _,?_⟩
    rw [tag,q,←mark,colour_point,if_pos g]
  · intro x a y _ e
    have d : x ∈ insert y P := by rw [←show insert x P = insert y P from e]; simp
    exact (mem_insert.mp d).resolve_right (in_ends.mp (mem_inter.mp a).1).1
  · intro T t
    obtain ⟨a,b,c⟩ := mem_filter.mp t
    obtain ⟨x,n,e⟩ := step_up b (by rw [p,s _ a])
    have q : T \ P = {x} := by
      rw [e]
      ext y
      simp only [mem_sdiff,mem_insert,mem_singleton]
      exact ⟨fun h => h.1.resolve_right h.2, fun t => ⟨Or.inl t,t.symm ▸ n⟩⟩
    rw [tag,q,←mark,colour_point] at c
    exact ⟨x,mem_inter.mpr ⟨in_ends.mpr ⟨n,e ▸ a⟩,by split at c <;> first | assumption | contradiction⟩,e.symm⟩

def rowN (Q : Row) (m : ℕ) := selected (fun T => if T ⊆ Q then 1 else 0 : Row → ℕ) cells m

def endN (P : Row) (m : ℕ) := selected (fun T => if P ⊆ T then 1 else 0 : Row → ℕ) cells m

def markN (I P : Row) (m : ℕ) :=
  selected (fun T => if P ⊆ T ∧ tag I P T = 1 then 1 else 0 : Row → ℕ) cells m

theorem rowN_eq (Q : Row) (m : ℕ) : (subrows (readMask cells m) Q).card = rowN Q m :=
  selected_count m (fun T => T ⊆ Q)

theorem endN_eq (p : P ∈ board.powersetCard 2) (m : ℕ) :
    (localEnds board (readMask cells m) P).card = endN P m := by
  have s : Uniform 3 (readMask cells m) := fun _ h => (mem_powersetCard.mp (mask_inside m h)).2
  rw [local_ends_global (mask_inside m),ends_eq s (mem_powersetCard.mp p).2]
  exact selected_count m (fun T => P ⊆ T)

theorem markN_eq (I : Row) (p : P ∈ board.powersetCard 2) (m : ℕ) :
    ((localEnds board (readMask cells m) P) ∩ I).card = markN I P m := by
  have s : Uniform 3 (readMask cells m) := fun _ h => (mem_powersetCard.mp (mask_inside m h)).2
  rw [local_ends_global (mask_inside m),marked_ends s I (mem_powersetCard.mp p).2]
  exact selected_count m (fun T => P ⊆ T ∧ tag I P T = 1)

def pairBoard (f : PairPay) (I : Row) (m : ℕ) : ℤ :=
  (edgeRows.map fun P =>
    let y := markN I P m
    f (colour I P) (colour I (board \ P)) (endN P m - y) y).sum

theorem pair_board_eq (f : PairPay) (I : Row) (m : ℕ) :
    localPairs I f board (readMask cells m) = pairBoard f I m := by
  rw [pairBoard,←edge_sum]
  apply sum_congr rfl
  intro P p
  have h := colour_count I (localEnds board (readMask cells m) P)
  rw [colour,endN_eq p,markN_eq I p] at h
  dsimp only
  rw [markN_eq I p]
  congr 1
  omega


end Order16

end Sauer.Links
