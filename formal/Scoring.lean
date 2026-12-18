import BlockCharge
import CutsSixteen

/- Weighted identities for the incidence relation on sixteen points. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

abbrev Pt := Fin 16
abbrev Row := Finset Pt
abbrev Fam := Family Pt

def holes (G : Fam) := layer Pt 3 \ G
def tet (G : Fam) := simplices G 3
def loss (D : Fam) (T : Row) := ∑ P ∈ T.powersetCard 2, deg2 D P

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}

theorem sz_holes (G : Fam) : Uniform 3 (holes G) := comp_uniform G
theorem sz_tet (G : Fam) : Uniform 4 (tet G) := fun _ h => (simplex.mp h).1

theorem subface (u : G.IsUniform 3) (a : B ⊆ tet G) (t : T ∈ B) :
    subrows G T = T.powersetCard 3 := by
  ext X
  constructor
  · intro h
    obtain ⟨g,l⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨l,u _ g⟩
  · intro h
    exact mem_filter.mpr ⟨(simplex.mp (a t)).2 h,(mem_powersetCard.mp h).1⟩

theorem insideG (u : G.IsUniform 3) : G ⊆ layer Pt 3 :=
  fun _ t => on_layer.mpr (u _ t)

theorem no_hole (b : A ∈ tet G) (d : T ∈ holes G) : ¬T ⊆ A :=
  fun e => (mem_sdiff.mp d).2 ((simplex.mp b).2 (mem_powersetCard.mpr ⟨e,sz_holes G _ d⟩))

theorem mem_holes (s : T.card = 3) : T ∈ holes G ↔ T ∉ G :=
  mem_sdiff.trans (and_iff_right (on_layer.mpr s))

theorem under : T ∈ subrows D U ↔ T ∈ D ∧ T ⊆ U := mem_filter

theorem over : U ∈ supers B T ↔ U ∈ B ∧ T ⊆ U := mem_filter

theorem layer16 (k : ℕ) : (layer Pt k).card = Nat.choose 16 k := by
  rw [layer_size,Fintype.card_fin]

theorem supers16 (q : T.card = k) (v : k ≤ l) :
    (supers (layer Pt l) T).card = (16-k).choose (l-k) := by
  rw [extensions q v,Fintype.card_fin]

theorem weighted (D B : Fam) (f : Row → Row → ℤ) :
    (∑ A ∈ B, ∑ T ∈ subrows D A, f T A) =
      ∑ T ∈ D, ∑ A ∈ supers B T, f T A := by
  simp only [subrows,supers,sum_filter]
  rw [sum_comm]

theorem weighted_on (B : Fam) (k : ℕ) (f : Row → Row → ℤ) :
    (∑ A ∈ B, ∑ T ∈ A.powersetCard k, f T A) =
      ∑ T ∈ layer Pt k, ∑ A ∈ supers B T, f T A := by
  rw [←weighted]
  simp_rw [all_sub]

theorem weighted_const (D B : Fam) (f : Row → ℤ) :
    (∑ A ∈ B, ∑ T ∈ subrows D A, f T) =
      ∑ T ∈ D, (supers B T).card * f T := by
  rw [weighted D B (fun T _ => f T)]
  simp only [sum_const,nsmul_eq_mul]

theorem weighted_all (q : Uniform k D) (v : k ≤ l) (f : Row → ℤ) :
    (∑ A ∈ layer Pt l, ∑ T ∈ subrows D A, f T) =
      ((16-k).choose (l-k) : ℕ) * ∑ T ∈ D, f T := by
  rw [weighted_const,mul_sum]
  exact sum_congr rfl fun T t => by rw [supers16 (q _ t) v]

theorem on_faces (h : G.IsUniform 3) (f : Row → Row → ℤ) :
    (∑ A ∈ tet G, ∑ T ∈ A.powersetCard 3, f T A) =
      ∑ T ∈ G, ∑ A ∈ supers (tet G) T, f T A := by
  rw [←weighted]
  exact sum_congr rfl fun _ a => by rw [subface h (Subset.refl _) a]

theorem face_sum (h : G.IsUniform 3) (f : Row → ℤ) :
    (∑ A ∈ tet G, ∑ T ∈ A.powersetCard 3, f T) =
      ∑ T ∈ G, (valence (tet G) T : ℤ) * f T := by
  rw [on_faces h (fun T _ => f T)]
  simp only [sum_const,nsmul_eq_mul,valence]

end Order16

end Sauer.Links
