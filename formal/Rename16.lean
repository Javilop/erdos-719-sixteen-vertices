import BoardZones

/- Transport of subfamilies, holes and marks under a permutation. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def rename (e : Relab) (D : Fam) : Fam := D.image (Finset.image e)

variable (e : Relab)
theorem rename_card (D : Fam) : (rename e D).card = D.card :=
  card_image_of_injective _ (image_injective e.injective)

theorem rename_mem (D : Fam) (T : Row) : T.image e ∈ rename e D ↔ T ∈ D := by
  simp only [rename,mem_image,image_inj e.injective,exists_eq_right]

theorem rename_ext (h : ∀ X : Row, X.image e ∈ D ↔ X ∈ F) : D = rename e F := by
  ext T
  have b : (T.image e.symm).image e = T := by simp [image_image]
  rw [←b,rename_mem,h]

theorem rename_sub (T P : Row) : T.image e ⊆ P.image e ↔ T ⊆ P := by
  refine ⟨?_,fun b => image_subset_image b⟩
  intro b x t
  obtain ⟨y,h,g⟩ := mem_image.mp (b (mem_image_of_mem e t))
  exact e.injective g ▸ h

theorem rename_pc (T : Row) (k : ℕ) :
    (T.image e).powersetCard k = rename e (T.powersetCard k) := by
  apply rename_ext e
  intro X
  rw [mem_powersetCard,mem_powersetCard,rename_sub,card_image_of_injective _ e.injective]

theorem rename_under (D : Fam) (T : Row) :
    subrows (rename e D) (T.image e) = rename e (subrows D T) := by
  apply rename_ext e
  intro X
  rw [under,under,rename_mem,rename_sub]

theorem rename_col (I T : Row) : colour (I.image e) (T.image e) = colour I T := by
  rw [colour,←image_inter _ _ e.injective,card_image_of_injective _ e.injective]; rfl

theorem rename_tag (I P T : Row) :
    tag (I.image e) (P.image e) (T.image e) = tag I P T := by
  rw [tag,←image_sdiff _ _ e.injective,rename_col]; rfl

theorem rename_sum (D : Fam) (f : Row → ℤ) :
    (∑ T ∈ rename e D, f T) = ∑ T ∈ D, f (T.image e) := by
  rw [rename,sum_image (image_injective e.injective).injOn]

theorem rename_blank (D : Fam) (U : Row) :
    blanks (rename e D) (U.image e) = rename e (blanks D U) := by
  apply rename_ext e
  intro X
  rw [blanks,blanks,mem_filter,mem_filter,rename_pc,rename_mem,rename_under,rename_card]

theorem rename_end (U : Row) (D : Fam) (P : Row) :
    localEnds (U.image e) (rename e D) (P.image e) = (localEnds U D P).image e := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  have mem (U : Row) : e y ∈ U.image e ↔ y ∈ U := by
    simp only [mem_image,e.injective.eq_iff,exists_eq_right]
  rw [mem,localEnds,localEnds,mem_filter,mem_filter,mem_sdiff,mem_sdiff,
      mem,mem,←image_insert,rename_mem]

theorem rename_clean {e : Relab} (h : clean I U D) :
    clean (I.image e) (U.image e) (rename e D) := by
  rw [clean,rename_blank]
  intro Q q
  obtain ⟨P,p,rfl⟩ := mem_image.mp q
  refine disjoint_left.mpr ?_
  intro x a b
  obtain ⟨i,u,rfl⟩ := mem_image.mp a
  obtain ⟨j,v,f⟩ := mem_image.mp b
  exact disjoint_left.mp (h P p) u (e.injective f ▸ v)


end Order16

end Sauer.Links
