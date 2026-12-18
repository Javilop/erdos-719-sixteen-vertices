import TestsVP

/- Recovering every five-point score from its own ten hole bits. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


def blanks (D : Fam) (U : Row) : Fam :=
  (U.powersetCard 4).filter (fun Q => (subrows D Q).card = 0)

def localStep (b : ℕ) (I : Row) (D : Fam) (g : ℕ → ℕ → ℤ) (U : Row) :=
  ∑ Q ∈ U.powersetCard 4,
   stepFee b (colour I U) (colour I Q) * g (colour I Q) (subrows D Q).card

def localEnds (U : Row) (D : Fam) (P : Row) :=
  (U \ P).filter (fun x => insert x P ∈ D)

def localPairs (I : Row) (f : PairPay) (U : Row) (D : Fam) : ℤ :=
  ∑ P ∈ U.powersetCard 2, f (colour I P) (colour I (U \ P))
   ((localEnds U D P) \ I).card ((localEnds U D P) ∩ I).card

def localScore (w : Rates) (d : Bool) (b : ℕ) (I U : Row) (D : Fam) : ℤ :=
  let z := (blanks D U).card
  unitCost d * D.card + w.block*z + w.twin*twice z + w.cross*(2*((z:ℤ)*D.card)) +
    localStep b I D w.step U + arms I w.arm D + fans I w.star D + localPairs I w.pair U D

def clean (I U : Row) (D : Fam) : Prop := ∀ Q ∈ blanks D U, Disjoint Q I
instance (I U : Row) (D : Fam) : Decidable (clean I U D) := by
  unfold clean
  infer_instance

theorem sub_twice (p : Q ⊆ U) (D : Fam) : subrows (subrows D U) Q = subrows D Q := by
  ext X
  simp only [under]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans p⟩,h.2⟩⟩

theorem is_blank (G : Fam) (U : Row) :
    blanks (subrows (holes G) U) U = subrows (tet G) U := by
  ext Q
  simp only [blanks,mem_filter,mem_powersetCard,under,card_eq_zero]
  constructor
  · rintro ⟨⟨e,q⟩,z⟩
    rw [sub_twice e] at z
    refine ⟨simplex.mpr ⟨q,?_⟩,e⟩
    intro T t
    by_contra v
    exact notMem_empty T (z ▸ under.mpr ⟨(mem_holes (mem_powersetCard.mp t).2).mpr v,
      (mem_powersetCard.mp t).1⟩)
  · rintro ⟨a,e⟩
    rw [sub_twice e]
    exact ⟨⟨e,sz_tet G _ a⟩,eq_empty_iff_forall_notMem.mpr
      fun _ t => no_hole a (under.mp t).1 (under.mp t).2⟩

theorem local_ends_eq (D : Fam) (U P : Row) :
    localEnds U (subrows D U) P = ends (subrows D U) P := by
  ext x
  simp only [in_ends,localEnds,mem_filter,mem_sdiff,under,insert_subset_iff]
  tauto

theorem local_score_eq (G : Fam) (I U : Row) (w : Rates) (d : Bool) :
    localScore w d I.card I U (subrows (holes G) U) = fiveScore w d G I U := by
  have e : localStep I.card I (subrows (holes G) U) w.step U =
      cons I (holes G) w.step U := by
    refine sum_congr rfl ?_
    intro Q q
    rw [sub_twice (mem_powersetCard.mp q).1]
  simp only [localScore,fiveScore,is_blank,e,localPairs,pairSlice,pairPrice,local_ends_eq]

theorem local_clean {d : Bool} (s : Instance d G I) (U : Row) :
    clean I U (subrows (holes G) U) := by
  rw [clean,is_blank]
  exact fun _ a => s.clear _ (under.mp a).1

theorem inside_holes (G : Fam) (U : Row) : subrows (holes G) U ⊆ U.powersetCard 3 :=
  fun _ h => mem_powersetCard.mpr ⟨(under.mp h).2,sz_holes G _ (under.mp h).1⟩


end Order16

end Sauer.Links
