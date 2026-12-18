import Expose
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- Exact one-step exposure bound by an involution on labelled choices. -/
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

def choices (J : Family Point) (A I : Finset Point) (x : Point) (p : Trial) :=
  (freePts A I p).filter fun y => swapIn A x y ∉ J

theorem num_choices (u : A.card = 4) (m : x ∈ A) (a : A ∈ J)
    (n : A ∉ design p) (e : I ⊆ A) :
    13 - valence J (A.erase x) - I.card ≤ (choices J A I x p).card := by
  let R := (freePts A I p).filter fun y => swapIn A x y ∈ J
  have inj : Set.InjOn (swapIn A x) R := by
    intro y i z j h
    have d := swapIn_move u m (available.mp (mem_filter.mp i).1).1
    have f := swapIn_move u m (available.mp (mem_filter.mp j).1).1
    exact (f.mem.mp (h ▸ d.intoP)).resolve_right fun v => d.notU v.1
  have out : A ∉ R.image (swapIn A x) := by
    intro q
    obtain ⟨y,i,h⟩ := mem_image.mp q
    have d := swapIn_move u m (available.mp (mem_filter.mp i).1).1
    exact d.notU (h ▸ d.intoP)
  have sub : insert A (R.image (swapIn A x)) ⊆ supers J (A.erase x) := by
    refine insert_subset (mem_filter.mpr ⟨a,erase_subset _ _⟩) ?_
    intro Y t
    obtain ⟨y,i,rfl⟩ := mem_image.mp t
    exact mem_filter.mpr ⟨(mem_filter.mp i).2,subset_insert _ _⟩
  have b := card_le_card sub
  rw [card_insert_of_notMem out,card_image_of_injOn inj] at b
  have l : R.card + (choices J A I x p).card = 12-I.card :=
    (card_filter_add_card_filter_not (s:=freePts A I p) (fun y => swapIn A x y ∈ J)).trans
      (num_free u n e)
  unfold valence
  omega

def switch (A : Finset Point) (x : Point) (d : Σ _p : Trial, Point) : Σ _p : Trial, Point :=
  ⟨turn A x d.1 d.2,tip A d.1 x⟩

theorem switch_count (u : A.card = 4) (m : x ∈ A) (e : I ⊆ A) (o : x ∉ I)
    (J : Family Point) :
    ((passes J A I).sigma (choices J A I x)).card ≤
      ((passes J A (insert x I)).sigma (freePts A I)).card := by
  have l : Set.LeftInvOn (switch A x) (switch A x)
      ((passes J A I).sigma (choices J A I x)) := by
    rintro ⟨p,y⟩ h
    have t := mem_sigma.mp h
    have n := (passing.mp t.1).1
    have f := (mem_filter.mp t.2).1
    change (⟨turn A x (turn A x p y) (tip A p x),tip A (turn A x p y) x⟩ : Σ _p : Trial, Point)
      = ⟨p,y⟩
    rw [turn_back u n m f,turn_new u n m f]
  refine card_le_card_of_injOn (switch A x) ?_ l.injOn
  rintro ⟨p,y⟩ h
  obtain ⟨ok,c⟩ := mem_sigma.mp h
  obtain ⟨f,b⟩ := mem_filter.mp c
  exact mem_sigma.mpr (turn_ok u m e o ok f b)

theorem one_draw (u : A.card = 4) (a : A ∈ J) (m : x ∈ A) (e : I ⊆ A) (o : x ∉ I) :
    (13-valence J (A.erase x)-I.card) * (passes J A I).card ≤
      (12-I.card)*(passes J A (insert x I)).card := by
  have w := switch_count u m e o J
  rw [card_sigma,card_sigma] at w

  have l : (∑ _p ∈ passes J A I, (13-valence J (A.erase x)-I.card)) ≤
      (∑ p ∈ passes J A I,(choices J A I x p).card) :=
    sum_le_sum (s:=passes J A I) fun _ t => num_choices u m a (passing.mp t).1 e
  have r : (∑ p ∈ passes J A (insert x I), (freePts A I p).card) =
      (∑ _p ∈ passes J A (insert x I), (12-I.card)) :=
    sum_congr (s₁:=passes J A (insert x I)) rfl fun _ t => num_free u (passing.mp t).1 e
  rw [r,sum_const,smul_eq_mul,mul_comm] at w
  rw [sum_const,smul_eq_mul,mul_comm] at l
  exact l.trans w

end Order16

end Sauer.Links
