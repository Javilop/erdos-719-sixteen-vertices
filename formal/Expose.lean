import DesignLaw

/- Switching two outside points keeps all previously exposed choices fixed. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing
variable {Point : Type*} [LinearOrder Point] [Fintype Point] [Quad Point]
local notation "Trial" => Equiv.Perm Point
variable {A B I K : Finset Point} {x y z : Point} {p : Equiv.Perm Point} {J : Family Point}

omit [Fintype Point] [Quad Point] in
theorem image_fix (e : Trial) (h : ∀ t ∈ A, e t = t) : A.image e = A := by
  calc
    _ = A.image id := image_congr (fun t u => h t u)
    _ = _ := image_id

omit [LinearOrder Point] [Fintype Point] [Quad Point] in
theorem fixed_out (e : Trial) (h : ∀ t ∈ A, e t = t) (o : y ∉ A) : e y ∉ A := by
  intro t
  exact o ((e.injective (h _ t)) ▸ t)

theorem rotation_miss (e : Trial) (h : ∀ t ∈ A, e t = t) (n : A ∉ design p) :
    A ∉ design (rotate e p) := by
  intro t
  exact n ((image_design _ _ _).mp (by rwa [image_fix e h]))

theorem rotation_tip (u : A.card = 4) (m : x ∈ A) (n : A ∉ design p)
    (e : Trial) (h : ∀ t ∈ A, e t = t) :
    tip A (rotate e p) x = e (tip A p x) := by
  obtain ⟨o,q⟩ := tip_spec u m n
  apply tip_eq u m (rotation_miss e h n) (fixed_out e h o)
  have f : ∀ t ∈ A.erase x, e t = t := fun _ a => h _ (mem_erase.mp a).2
  have v := (image_design p e _).mpr q
  rwa [swapIn,image_insert,image_fix _ f] at v

/-- I indexes the faces already exposed. -/
def passes (J : Family Point) (A I : Finset Point) : Finset Trial :=
  univ.filter fun p => A ∉ design p ∧ ∀ x ∈ I, swapIn A x (tip A p x) ∉ J

def freePts (A I : Finset Point) (p : Trial) :=
  (A ∪ I.image (tip A p))ᶜ

theorem passing : p ∈ passes J A I ↔
    A ∉ design p ∧ ∀ t ∈ I, swapIn A t (tip A p t) ∉ J :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem available : y ∈ freePts A I p ↔ y ∉ A ∧ ∀ t ∈ I, y ≠ tip A p t := by
  simp only [freePts,mem_compl,mem_union,mem_image,not_or,not_exists,not_and,ne_comm]

theorem num_free (u : A.card = 4) (n : A ∉ design p) (e : I ⊆ A) :
    (freePts A I p).card = 12-I.card := by
  have d : Disjoint A (I.image (tip A p)) := by
    refine disjoint_left.mpr ?_
    intro z a b
    obtain ⟨t,tI,rfl⟩ := mem_image.mp b
    exact (tip_spec u (e tI) n).1 a
  rw [freePts,card_compl,Quad.size,card_union_of_disjoint d,
    card_image_of_injOn ((tip_inj u n).mono e),u]
  omega

def turn (A : Finset Point) (x : Point) (p : Trial) (y : Point) :=
  rotate (Equiv.swap (tip A p x) y) p

theorem fixed_swap (x : Point) (u : A.card = 4) (n : A ∉ design p)
    (m : x ∈ A) (f : y ∈ freePts A I p) :
    ∀ a ∈ A, Equiv.swap (tip A p x) y a = a := by
  intro a t
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun h => (tip_spec u m n).1 (h ▸ t)
  · exact fun h => (available.mp f).1 (h ▸ t)

theorem turn_new (u : A.card = 4) (n : A ∉ design p)
    (m : x ∈ A) (f : y ∈ freePts A I p) : tip A (turn A x p y) x = y := by
  rw [turn,rotation_tip u m n _ (fixed_swap x u n m f),Equiv.swap_apply_left]

theorem turn_old (u : A.card = 4) (n : A ∉ design p)
    (m : x ∈ A) (e : I ⊆ A) (o : x ∉ I) (f : y ∈ freePts A I p)
    (i : z ∈ I) : tip A (turn A x p y) z = tip A p z := by
  rw [turn,rotation_tip u (e i) n _ (fixed_swap x u n m f)]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h => o (tip_inj u n (e i) m h ▸ i)) (Ne.symm ((available.mp f).2 _ i))

theorem turn_back (u : A.card = 4) (n : A ∉ design p)
    (m : x ∈ A) (f : y ∈ freePts A I p) :
    turn A x (turn A x p y) (tip A p x) = p := by
  unfold turn
  rw [rotation_tip u m n _ (fixed_swap x u n m f),Equiv.swap_apply_left,Equiv.swap_comm y]
  ext v
  exact Equiv.swap_apply_self _ _ _

theorem turn_ok (u : A.card = 4) (m : x ∈ A) (e : I ⊆ A) (o : x ∉ I)
    (ok : p ∈ passes J A I) (f : y ∈ freePts A I p) (h : swapIn A x y ∉ J) :
    turn A x p y ∈ passes J A (insert x I) ∧ tip A p x ∈ freePts A I (turn A x p y) := by
  obtain ⟨n,t⟩ := passing.mp ok
  refine ⟨passing.mpr ⟨rotation_miss _ (fixed_swap x u n m f) n,?_⟩,
    available.mpr ⟨(tip_spec u m n).1,?_⟩⟩
  · intro l a
    rcases mem_insert.mp a with rfl|a
    · rwa [turn_new u n m f]
    · rw [turn_old u n m e o f a];exact t _ a
  intro l a
  rw [turn_old u n m e o f a]
  exact fun q => o ((tip_inj u n m (e a) q).symm ▸ a)

end Order16

end Sauer.Links
