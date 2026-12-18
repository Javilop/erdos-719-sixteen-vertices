import LowerSixteen
import Fifteen

/- Cloning and the increment from fifteen to sixteen. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing Fifteen

variable {J : Family (Fin 16)} {u v : Fin 16}

theorem choose_extra (d : u ≠ v) (hi : 56 ≤ (Link u J).card) :
    ∃ W : Finset (Fin 16), u ∉ W ∧ v ∉ W ∧
      (∀ I ∈ W.powersetCard 2, I ∉ Link u J) ∧ 58 ≤ (Link u J).card + W.card := by
  let S := (univ.erase u).erase v
  have s : S.card = 14 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨d.symm,mem_univ v⟩),
      card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
  have out : u ∉ S := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have ex : v ∉ S := notMem_erase _ _
  by_cases a : (Link u J).card ≥ 57
  · obtain ⟨w,h⟩ := card_pos.mp (show 0 < S.card by omega)
    have sub : ({w} : Finset (Fin 16)) ⊆ S := singleton_subset_iff.mpr h
    refine ⟨{w},fun t => out (sub t),fun t => ex (sub t),?_,by rw [card_singleton]; omega⟩
    intro I i
    have := card_le_card (mem_powersetCard.mp i).1
    rw [card_singleton,(mem_powersetCard.mp i).2] at this
    omega
  have miss : ¬ S.powersetCard 2 ⊆ Link u J := by
    intro h
    have t := card_le_card h
    rw [card_powersetCard,s,show Nat.choose 14 2 = 91 by decide] at t
    omega
  obtain ⟨W,w,y⟩ := not_subset.mp miss
  obtain ⟨p,e⟩ := mem_powersetCard.mp w
  refine ⟨W,fun g => out (p g),fun g => ex (p g),?_,by omega⟩
  intro I i
  rwa [eq_of_subset_of_card_le (mem_powersetCard.mp i).1 (by rw [e,(mem_powersetCard.mp i).2])]

theorem clone_gain (p : J.IsUniform 3) (z : simplices J 3 = ∅) (a : v ∉ pts J) :
    J.card + 58 ≤ Hypergraph.cliqueExtremalNumber 16 3 4 := by
  by_cases l : J.card ≤ 277
  · have := Turan.lower16
    omega
  have high : ∃ u ∈ pts J, 56 ≤ (Link u J).card := by
    by_contra! h
    have c := absent_bound a
    have b : (∑ u ∈ pts J, (Link u J).card) ≤ ∑ _u ∈ pts J, 55 :=
      sum_le_sum (fun u y => Nat.le_of_lt_succ (h u y))
    rw [link_card_sum (r:=3) p,sum_const,smul_eq_mul] at b
    omega
  obtain ⟨w,t,g⟩ := high
  have d : w ≠ v := fun e => a (e ▸ t)
  obtain ⟨W,o,e,m,r⟩ := choose_extra d g
  obtain ⟨L,h,z',eq⟩ := clone_step p z a d o e m
  have q := free_bound h z'
  omega

theorem free_step {J : Family (Fin 15)} (p : J.IsUniform 3)
    (z : ¬J.ContainsCompleteHypergraph 3 4) :
    J.card + 58 ≤ Hypergraph.cliqueExtremalNumber 16 3 4 := by
  let f : Fin 15 → Fin 16 := Fin.castSucc
  have g : Good f (pts J) := Fin.castSucc_injective 15 |>.injOn
  have old : simplices J 3 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun A a => z ⟨A,simplex.mp a⟩
  have e : simplices (ren f J) 3 = ∅ := by
    have s := relabel_sub g
    rw [old,show ren f (∅ : Family (Fin 15)) = ∅ by simp [ren]] at s
    exact subset_empty.mp s
  have w : (15 : Fin 16) ∉ pts (ren f J) := by
    intro q
    obtain ⟨U,u,a⟩ := point_iff.mp q
    obtain ⟨V,_,rfl⟩ := mem_image.mp u
    obtain ⟨x,_,h⟩ := mem_image.mp a
    have : x.val = 15 := congrArg Fin.val h
    omega
  have b := clone_gain (g.uniform inside_pts p) e w
  rwa [g.row_count inside_pts] at b

theorem gap : Hypergraph.cliqueExtremalNumber 15 3 4 + 58 ≤
    Hypergraph.cliqueExtremalNumber 16 3 4 := by
  classical
  have gen : ∀ P : Family (Fin 15) → Prop, (∀ J : Family (Fin 15), J.IsUniform 3 → P J →
      J.card + 58 ≤ Hypergraph.cliqueExtremalNumber 16 3 4) →
      Hypergraph.extremalNumber 15 3 P ≤ Hypergraph.cliqueExtremalNumber 16 3 4 - 58 := by
    intro P b
    unfold Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H h
    obtain ⟨a,z⟩ := mem_filter.mp h
    have u : H.IsUniform 3 := fun _ t => (mem_powersetCard.mp (mem_powerset.mp a t)).2
    exact Nat.le_sub_of_add_le (b _ u z)
  have q : Hypergraph.cliqueExtremalNumber 15 3 4 ≤
      Hypergraph.cliqueExtremalNumber 16 3 4 - 58 :=
    gen (fun H => ¬H.ContainsCompleteHypergraph 3 4) (fun _ u z => free_step u z)
  have := Turan.lower16
  omega

theorem one_less (i : Inputs) {J : Family (Fin 16)} {u : Fin 16}
    (j : J.IsUniform 3) (z : u ∉ pts J) :
    J.card + 58 ≤ Hypergraph.cliqueExtremalNumber 16 3 4 + 3*nup (simplices J 3) := by
  obtain ⟨K,s,c,p⟩ := compress j (by decide : 0 < 15) (absent_bound z)
  have b := Fifteen.numeric_fifteen i s
  unfold costOK at b
  have d := gap
  omega

end Order16

end Sauer.Links
