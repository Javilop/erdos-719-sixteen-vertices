import FourPositions

/- Four exposures and the lower bound for surviving blocks. -/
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

def cdeg (J : Family Point) (A : Finset Point) (x : Point) := valence J (A.erase x)

def prod4 (a b c d : ℕ) : ℕ := (13-a)*(12-b)*(11-c)*(10-d)

theorem none_exposed (u : A.card = 4) (J : Family Point) :
    (passes J A ∅).card = 12*(present A).card := by
  have v : passes J A ∅ = (present A)ᶜ := by
    ext p
    simp [passing,present]
  rw [v,card_compl,rate u]
  omega

private theorem combine {p q r s a b c d e : ℕ}
    (i : p*a ≤ 12*b) (j : q*b ≤ 11*c) (k : r*c ≤ 10*d) (l : s*d ≤ 9*e) :
    p*q*r*s*a ≤ 11880*e := by
  calc
    _ = s*(r*(q*(p*a))) := by ring
    _ ≤ s*(r*(q*(12*b))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ i))
    _ = 12*(s*(r*(q*b))) := by ring
    _ ≤ 12*(s*(r*(11*c))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ j))
    _ = 132*(s*(r*c)) := by ring
    _ ≤ 132*(s*(10*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k)
    _ = 1320*(s*d) := by ring
    _ ≤ 1320*(9*e) := Nat.mul_le_mul_left _ l
    _ = _ := by ring

theorem four_draws {t : Point} (u : A.card = 4) (a : A ∈ J)
    (eq : ({t,z,y,x} : Finset Point) = A) :
    prod4 (cdeg J A x) (cdeg J A y) (cdeg J A z) (cdeg J A t) *
      (12*(present A).card) ≤ 11880*(passes J A A).card := by
  obtain ⟨to',zo,yo⟩ := distinct4 u eq
  have w : t ∈ A := eq ▸ mem_insert_self _ _
  have s : ({z,y,x} : Finset Point) ⊆ A := eq ▸ subset_insert _ _
  have v : z ∈ A := s (mem_insert_self _ _)
  have f := (subset_insert z ({y,x} : Finset Point)).trans s
  have r : y ∈ A := f (mem_insert_self _ _)
  have b := (subset_insert y ({x} : Finset Point)).trans f
  have m : x ∈ A := b (mem_singleton_self _)
  have h₀ := one_draw u a m (empty_subset _) (notMem_empty _)
  have h₁ := one_draw u a r b (show y ∉ ({x} : Finset Point) by simpa using yo)
  have h₂ := one_draw u a v f zo
  have h₃ := one_draw u a w s to'
  rw [card_empty,none_exposed u] at h₀
  rw [card_singleton] at h₁
  rw [card_pair yo] at h₂
  rw [eq,card_insert_of_notMem zo,card_pair yo] at h₃
  have r₁ (n : ℕ) : 13-n-1 = 12-n := by omega
  have r₂ (n : ℕ) : 13-n-2 = 11-n := by omega
  have r₃ (n : ℕ) : 13-n-3 = 10-n := by omega
  rw [r₁] at h₁
  rw [r₂] at h₂
  rw [r₃] at h₃
  exact combine h₀ h₁ h₂ h₃

open scoped Classical in
theorem no_contact (s : Uniform 4 J) (a : A ∈ J) (r : p ∈ passes J A A) :
    ¬ Lottery.struck J design p A := by
  obtain ⟨n,k⟩ := passing.mp r
  rintro ⟨B,h,t⟩
  obtain ⟨b,y⟩ := mem_inter.mp h
  have e : A ≠ B := fun d => n (d.symm ▸ y)
  have d := naming ((s _ a).trans (s _ b).symm) e t
  have f : swapIn A (namePt A B) (namePt B A) = B := d.expand.symm
  have g := tip_eq (s _ a) d.fromU n d.notU (f.symm ▸ y)
  apply k _ d.fromU
  rwa [g,f]

open scoped Classical in
theorem split_trials (s : Uniform 4 J) (a : A ∈ J) :
    (univ.filter fun p => Lottery.struck J design p A).card + (passes J A A).card ≤
      13*(present A).card := by
  have d : Disjoint (univ.filter fun p => Lottery.struck J design p A) (passes J A A) :=
    disjoint_left.mpr fun _ h q => no_contact s a q (mem_filter.mp h).2
  rw [←card_union_of_disjoint d,←rate (s _ a)]
  exact card_le_univ _

end Order16

end Sauer.Links
