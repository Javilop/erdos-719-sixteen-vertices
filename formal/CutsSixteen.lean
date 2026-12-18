import GapSixteen

/- The two deletions and the finite reduction on sixteen vertices. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing Fifteen
variable {J : Family (Fin 16)} {u v : Fin 16}

structure Critical (J : Family (Fin 16)) : Prop where
  sz : J.IsUniform 3
  bad : ¬ costOK J
  prev : ∀ K ⊂ J, costOK K

theorem Critical.degree (h : Critical J) (i : Inputs) (x : Fin 16) :
    59+2*nup (Link x (simplices J 3)) ≤ (Link x J).card := by
  obtain ⟨D,p⟩ := pack_exists (Link x (simplices J 3))
  let Y := (Link x J).image (insert x)
  let K := J \ (D ∪ Y)
  have out : x ∉ pts K := by
    intro w
    obtain ⟨T,t,a⟩ := point_iff.mp w
    exact (mem_sdiff.mp t).2 (mem_union_right _ (mem_image.mpr
      ⟨T.erase x,at_link.mpr ⟨notMem_erase _ _,by rw [insert_erase a]; exact (mem_sdiff.mp t).1⟩,
        insert_erase a⟩))
  obtain ⟨b,c⟩ := after_cut (Y:=Y) (K:=K) p rfl (fun m => out (pts_inside m))
  have sz : K.IsUniform 3 := fun _ q => h.sz _ (mem_sdiff.mp q).1
  have e := one_less i sz out
  have d : Y.card = (Link x J).card := cone_size (Subset.refl _)
  have a := h.bad
  unfold costOK at a
  omega

theorem Critical.expensive (h : Critical J) (pt : v ∈ pts (simplices J 3)) :
    2*nup (Link v (simplices J 3)) < tau 2 (Link v (simplices J 3)) := by
  obtain ⟨D,p⟩ := pack_exists (Link v (simplices J 3))
  have z : Uniform 4 (simplices J 3) := fun _ t => (simplex.mp t).1
  obtain ⟨C,c,d,t⟩ := tau_witness (r:=2) (at_link_size (v:=v) z)
  let Y := C.image (insert v)
  let K := J \ (D ∪ Y)
  have out : v ∉ pts (simplices K 3) := by
    intro w
    obtain ⟨T,l,a⟩ := point_iff.mp w
    obtain ⟨n,f⟩ := simplex.mp l
    have q : T ∈ simplices J 3 := simplex.mpr ⟨n,f.trans sdiff_subset⟩
    have r : T.erase v ∈ Link v (simplices J 3) :=
      at_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase a]⟩
    obtain ⟨I,m,g⟩ := d _ r
    have no : v ∉ I := fun b => notMem_erase _ _ (g b)
    have j : insert v I ∈ T.powersetCard 3 := mem_powersetCard.mpr
      ⟨insert_subset a (g.trans (erase_subset _ _)),by rw [card_insert_of_notMem no,c _ m]⟩
    exact (mem_sdiff.mp (f j)).2 (mem_union_right _ (mem_image_of_mem _ m))
  have lt : K ⊂ J := by
    obtain ⟨_,s⟩ := point_link pt
    obtain ⟨T,w,_⟩ := p.hit s
    exact ⟨sdiff_subset,fun a => (mem_sdiff.mp (a (links_inside J v (p.1 w)))).2 (mem_union_left _ w)⟩
  obtain ⟨b,e⟩ := after_cut (Y:=Y) (K:=K) p rfl out
  have s : Y.card ≤ C.card := card_image_le
  have r := h.prev _ lt
  have a := h.bad
  unfold costOK at r a
  omega

theorem Critical.high (h : Critical J) (i : Inputs) (pt : v ∈ active J) :
    79 ≤ (Link v J).card := by
  have z : Uniform 4 (simplices J 3) := fun _ t => (simplex.mp t).1
  have a := h.degree i v
  have b := h.expensive pt
  by_contra! less
  have l : Limited 9 (Link v (simplices J 3)) := nup_bound.mpr (by omega)
  have := (paid_iff (at_link_size z)).mp (nine_transfer i.nine _ (at_link_size z) l)
  omega

/-- All the local hypotheses used by the five integer certificates. -/
structure Fits (J : Family (Fin 16)) (I : Finset (Fin 16)) : Prop where
  size : I.card ≤ 4
  outside : ∀ B ∈ simplices J 3, Disjoint B I
  all : ∀ v, 59 ≤ (Link v J).card
  unmarked : ∀ v ∉ I, 79 ≤ (Link v J).card

theorem Critical.fit (h : Critical J) (i : Inputs) : Fits J (active J)ᶜ := by
  have z : Uniform 4 (simplices J 3) := fun _ t => (simplex.mp t).1
  have lo : 12 ≤ (active J).card := by
    by_contra! t
    have d : Paid 3 (simplices J 3) := four_twenty_bound i _ z (Or.inr (Nat.le_of_lt_succ t))
    obtain ⟨_,u,f,a⟩ := tau_witness (r:=3) z
    exact h.bad ((after_cover h.sz u f).trans (Nat.add_le_add_left (a.trans ((paid_iff z).mp d)) _))
  refine ⟨?_,?_,?_,?_⟩
  · rw [card_compl,Fintype.card_fin]; omega
  · intro B b
    exact disjoint_left.mpr fun x p q => (mem_compl.mp q) (point_iff.mpr ⟨B,b,p⟩)
  · intro x
    have := h.degree i x
    omega
  · intro x t
    exact h.high i (by simpa using t)

def FiniteBound : Prop := ∀ G : Family (Fin 16), G.IsUniform 3 →
    ∀ I, Fits G I → 225 ≤ (560-G.card)+3*nup (simplices G 3)

theorem exclude (h : Critical J) (i : Inputs) (t : FiniteBound) : False := by
  have := t J h.sz _ (h.fit i)
  have w := Turan.lower16
  have c := card_le_card (show J ⊆ (univ : Finset (Fin 16)).powersetCard 3 from
    fun _ e => mem_powersetCard.mpr ⟨subset_univ _,h.sz _ e⟩)
  rw [card_powersetCard,card_univ,Fintype.card_fin,show Nat.choose 16 3 = 560 by decide] at c
  have b := h.bad
  unfold costOK at b
  omega

theorem numeric_sixteen (i : Inputs) (t : FiniteBound) (p : J.IsUniform 3) : costOK J := by
  classical
  by_contra v
  let L := J.powerset.filter fun X => ¬ costOK X
  have e : J ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),v⟩
  obtain ⟨G,g,m⟩ := exists_min_image L Finset.card ⟨J,e⟩
  obtain ⟨s,a⟩ := mem_filter.mp g
  have b := mem_powerset.mp s
  apply exclude (J:=G) _ i t
  refine ⟨fun _ h => p _ (b h),a,?_⟩
  intro K t
  by_contra h
  have w : K ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (t.1.trans b),h⟩
  exact (not_lt_of_ge (m K w)) (card_lt_card t)

end Order16

end Sauer.Links
