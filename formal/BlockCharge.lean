import LiveBound

/- The weighted packing lemma with arbitrary integral precision. -/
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

def weight (L a b c d : ℕ) :=
  L * 11880 / (13 * 11880 - 12 * prod4 a b c d)

private theorem local_amount {a b c d l r h : ℕ} (L : ℕ)
    (u : l+r ≤ 13*h) (v : prod4 a b c d * (12*h) ≤ 11880*r) :
    weight L a b c d * l ≤ L*h := by
  let k := prod4 a b c d
  let q := 13 * 11880 - 12 * k
  have bnd : 11880*l ≤ q*h := by
    unfold q
    rw [Nat.sub_mul, Nat.mul_assoc 12, Nat.mul_assoc 13]
    change k * (12*h) ≤ _ at v
    rw [mul_left_comm k 12] at v
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 11880)
  calc
    _ = weight L a b c d * (11880*l) := by ring
    _ ≤ weight L a b c d * (q*h) := Nat.mul_le_mul_left _ bnd
    _ = (L*11880/q*q)*h := by unfold weight; rw [←Nat.mul_assoc]
    _ ≤ L*11880*h := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = _ := by ring

/-- An ordered reading of the face degrees. -/
def Reading (J : Family Point) (A : Finset Point) (L k : ℕ) : Prop :=
  ∃ x y z t, ({t,z,y,x} : Finset Point) = A ∧
    cdeg J A t ≤ cdeg J A z ∧ cdeg J A z ≤ cdeg J A y ∧
    cdeg J A y ≤ cdeg J A x ∧
    k = weight L (cdeg J A x) (cdeg J A y) (cdeg J A z) (cdeg J A t)

open scoped Classical in
def credit (J : Family Point) (L : ℕ) (A : Finset Point) : ℕ :=
  if h : ∃ k, Reading J A L k then h.choose else 0

omit [Quad Point] [Fintype Point] in
theorem credit_spec (J : Family Point) (L : ℕ) (e : A.card = 4) :
    Reading J A L (credit J L A) := by
  obtain ⟨x,y,z,t,h,q,r,s⟩ := order4 e (cdeg J A)
  have f : ∃ k, Reading J A L k := ⟨_,x,y,z,t,h,q,r,s,rfl⟩
  rw [credit,dif_pos f]
  exact f.choose_spec

open scoped Classical in
theorem credit_bound (s : Uniform 4 J) (L : ℕ) :
    ∑ A ∈ J, credit J L A ≤ L * nup J := by
  have ex (A) (a : A ∈ J) : ∃ p, A ∈ design p := by
    obtain ⟨p,h⟩ := card_pos.mp (positive_rate (s _ a))
    exact ⟨p,(mem_filter.mp h).2⟩
  apply Lottery.packing design (fun p => (design_laws p).2.2) ex
  intro A a
  obtain ⟨x,y,z,t,e,_,_,_,v⟩ := credit_spec J L (s _ a)
  rw [v]
  exact local_amount L (split_trials s a) (four_draws (s _ a) a e)

theorem weight_sixteen {G : Family (Fin 16)} (s : Uniform 4 G) (L : ℕ) :
    ∑ A ∈ G, credit G L A ≤ L * nup G := by
  let _ : Quad (Fin 16) := binary
  exact credit_bound s L

end Order16

end Sauer.Links
