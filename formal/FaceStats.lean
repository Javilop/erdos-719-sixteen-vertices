import Moment16

/- The allowable face profiles and the three neighbouring faces. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

variable {G D F B : Fam} {A U T P Q V I : Row} {x y : Pt} {l k n : ℕ}


theorem step_up (s : T ⊆ A) (c : T.card + 1 = A.card) :
    ∃ x ∉ T, A = insert x T := by
  obtain ⟨x,h⟩ := card_eq_one.mp (show (A \ T).card = 1 by rw [card_sdiff_of_subset s]; omega)
  have w : x ∈ A \ T := h.symm ▸ mem_singleton_self x
  obtain ⟨a,b⟩ := mem_sdiff.mp w
  refine ⟨x,b,?_⟩
  symm
  exact eq_of_subset_of_card_le (insert_subset a s) (by rw [card_insert_of_notMem b,c])

theorem valence_upper (u : G.IsUniform 3) (t : T ∈ G) (p : P ∈ T.powersetCard 2) :
    deg2 (holes G) P + valence (tet G) T ≤ 13 := by
  obtain ⟨w,z⟩ := mem_powersetCard.mp p
  have b : deg2 (holes G) P + (supers G P).card = 14 := extend_pair u z
  have e : T ∈ supers G P := over.mpr ⟨t,w⟩
  obtain ⟨v,out,h⟩ := step_up w (by rw [u _ t,z])
  have tv : v ∈ T := by rw [h]; simp
  have mem (A) (a : A ∈ supers (tet G) T) : v ∈ A := (over.mp a).2 tv
  have lim : valence (tet G) T ≤ ((supers G P).erase T).card := by
    apply card_le_card_of_injOn (fun A => A.erase v)
    · intro A a
      obtain ⟨c,d⟩ := over.mp a
      apply mem_erase.mpr
      refine ⟨fun f => notMem_erase v A (by change A.erase v = T at f; rwa [f]),over.mpr ⟨?_,?_⟩⟩
      · exact (simplex.mp c).2 (mem_powersetCard.mpr
          ⟨erase_subset _ _,by rw [card_erase_of_mem (d tv),sz_tet G _ c]⟩)
      · intro x g
        exact mem_erase.mpr ⟨fun eq => out (eq ▸ g), d (w g)⟩
    · intro A a B b' q
      simpa only [insert_erase (mem A a),insert_erase (mem B b')] using congrArg (insert v) q
  rw [card_erase_of_mem e] at lim
  have := card_pos.mpr ⟨T,e⟩
  omega

theorem valence_lower (u : G.IsUniform 3) (t : T ∈ G) :
    13 ≤ valence (tet G) T + loss (holes G) T := extend_triple u t

theorem valence_range (u : G.IsUniform 3) (t : T ∈ G) : valence (tet G) T ≤ 13 := by
  obtain ⟨P,p⟩ := powersetCard_nonempty.mpr (show 2 ≤ T.card by rw [u _ t]; decide)
  have := valence_upper u t p
  omega

theorem positive_valence (a : A ∈ tet G) (p : T ∈ A.powersetCard 3) :
    1 ≤ valence (tet G) T :=
  card_pos.mpr ⟨A,over.mpr ⟨a,(mem_powersetCard.mp p).1⟩⟩

theorem other_faces (a : A.card = 4) (p : T ∈ A.powersetCard 3)
    (f : Row → ℤ) (z : f T = 0) :
    ∃ x ∉ T, A = insert x T ∧
    (∑ R ∈ A.powersetCard 3, f R) = ∑ P ∈ T.powersetCard 2, f (insert x P) := by
  obtain ⟨w,b⟩ := mem_powersetCard.mp p
  obtain ⟨x,out,e⟩ := step_up w (by rw [a,b])
  refine ⟨x,out,e,?_⟩
  rw [←add_sum_erase _ _ p,z,zero_add]
  symm
  apply sum_bij (fun P _ => insert x P)
  · intro P h
    obtain ⟨s,c⟩ := mem_powersetCard.mp h
    apply mem_erase.mpr
    refine ⟨fun g => out (g ▸ mem_insert_self x P), ?_⟩
    have q : x ∉ P := fun t => out (s t)
    rw [e]
    exact mem_powersetCard.mpr ⟨insert_subset_insert x s,by rw [card_insert_of_notMem q,c]⟩
  · intro P h Q g eq
    have np : x ∉ P := fun t => out ((mem_powersetCard.mp h).1 t)
    have nq : x ∉ Q := fun t => out ((mem_powersetCard.mp g).1 t)
    simpa only [erase_insert np,erase_insert nq] using congrArg (fun Z => Z.erase x) eq
  · intro R h
    obtain ⟨l,r⟩ := mem_erase.mp h
    obtain ⟨s,c⟩ := mem_powersetCard.mp r
    rw [e] at s
    have q : x ∈ R := by
      by_contra v
      exact l (eq_of_subset_of_card_le
        (fun y a => (mem_insert.mp (s a)).resolve_left fun b => v (b ▸ a))
        (by rw [b,c]))
    refine ⟨R.erase x,mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem q,c]⟩,insert_erase q⟩
    intro y i
    exact (mem_insert.mp (s (mem_erase.mp i).2)).resolve_left (mem_erase.mp i).1
  · intros; rfl


end Order16

end Sauer.Links
