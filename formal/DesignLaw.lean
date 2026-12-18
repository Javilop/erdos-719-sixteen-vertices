import QuadBinary
import Lottery
import Extensions

/- The binary design and the four distinct replacements of a missed block. -/
set_option autoImplicit false
open Finset Sauer.Small
noncomputable section
namespace Sauer.Links
variable {α : Type*} [LinearOrder α]
variable {F H M N C D : Family α} {v : α} {r b : ℕ} {U T P Q : Finset α}

namespace Order16
open Missing

/-- Only the size and the no-shared-face condition are used. -/
class Quad (Pt : Type*) [LinearOrder Pt] [Fintype Pt] extends Inhabited Pt where
  size : Fintype.card Pt = 16
  blocks : Family Pt
  laws : blocks.card = 140 ∧ Uniform 4 blocks ∧ Packed blocks

@[instance_reducible] def binary : Quad (Fin 16) where
  default := 0
  size := Fintype.card_fin 16
  blocks := blocksSixteen
  laws := blocksSixteen_spec

variable {Point : Type*} [LinearOrder Point] [Fintype Point] [Quad Point]
local notation "Trial" => Equiv.Perm Point
variable {A B I K : Finset Point} {x y z : Point} {p : Equiv.Perm Point} {J : Family Point}

def design (p : Trial) := ren p Quad.blocks

theorem design_laws (p : Trial) :
    (design p).card = 140 ∧ Uniform 4 (design p) ∧ Packed (design p) := by
  obtain ⟨eq,u,pk⟩ := Quad.laws (Pt:=Point)
  have g : Good p univ := p.injective.injOn
  have sub : Inside univ (Quad.blocks (Pt:=Point)) := fun _ _ => subset_univ _
  exact ⟨(g.row_count sub).trans eq,g.uniform sub u,g.pack sub pk⟩

theorem completion (p : Trial) (h : A.card = 3) : ∃ B ∈ design p, A ⊆ B := by
  obtain ⟨e,u,d⟩ := design_laws p
  have mx (B) (b : B ∈ layer Point 3) : (supers (design p) B).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro Y a Z z
    obtain ⟨i,m⟩ := mem_filter.mp a
    obtain ⟨j,n⟩ := mem_filter.mp z
    exact d _ i _ j (touching_face ((u _ i).trans (u _ j).symm)
      (by rw [on_layer.mp b,u _ i]) m n)
  by_contra! h'
  have nz : supers (design p) A = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun U k => (h' _ (mem_filter.mp k).1) (mem_filter.mp k).2
  have a : (∑ T ∈ layer Point 3, (supers (design p) T).card) < ∑ _ ∈ layer Point 3, 1 :=
    sum_lt_sum mx ⟨A,on_layer.mpr h,by simp [nz]⟩
  rw [up_sum u 3,e,sum_const,smul_eq_mul,layer_size,Quad.size] at a
  exact (by decide : ¬ (140 * Nat.choose 4 3 < Nat.choose 16 3 * 1)) a

def present (A : Finset Point) : Finset Trial := univ.filter fun p => A ∈ design p

theorem image_design (p e : Trial) (A : Finset Point) :
    A.image e ∈ design (rotate e p) ↔ A ∈ design p := by
  have g : Good e univ := e.injective.injOn
  simp only [design,ren,mem_image]
  constructor
  · rintro ⟨Y,y,s⟩
    refine ⟨Y,y,?_⟩
    apply g.row_eq (subset_univ _) (subset_univ _)
    rw [image_image]
    exact s
  · rintro ⟨Y,y,rfl⟩
    exact ⟨Y,y,by rw [image_image]; rfl⟩

theorem same_rate (eq : A.card = B.card) : (present A).card = (present B).card := by
  obtain ⟨e,rfl⟩ := set_perm eq
  refine card_bij' (fun p _ => rotate e p) (fun p _ => (rotate e).symm p)
    ?_ ?_ (fun _ _ => (rotate e).symm_apply_apply _) (fun _ _ => (rotate e).apply_symm_apply _)
  · intro p h
    exact mem_filter.mpr ⟨mem_univ _,(image_design p e A).mpr (mem_filter.mp h).2⟩
  · intro p h
    refine mem_filter.mpr ⟨mem_univ _,(image_design _ e A).mp ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (mem_filter.mp h).2

theorem rate (h : A.card = 4) :
    Fintype.card Trial = 13*(present A).card := by
  have t : (∑ B ∈ layer Point 4, (present B).card) = ∑ _p : Trial, 140 := by
    have d (B) : (present B).card = ∑ p : Trial, if B ∈ design p then 1 else 0 := by
      rw [sum_boole,Nat.cast_id]; rfl
    simp_rw [d]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro p _
    have c := design_laws p
    have l : design p ⊆ layer Point 4 := fun _ b => on_layer.mpr (c.2.1 _ b)
    rw [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr l]
    exact c.1
  have d : (∑ _B ∈ layer Point 4, (present A).card) = ∑ _p : Trial, 140 :=
    (sum_congr rfl fun _ y => same_rate (h.trans (on_layer.mp y).symm)).trans t
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ,layer_size,Quad.size,
    show Nat.choose 16 4 = 1820 by decide] at d
  omega

theorem positive_rate (h : A.card = 4) : 0 < (present A).card := by
  have := rate h
  have t : 0 < Fintype.card Trial := Fintype.card_pos
  omega

def swapIn (A : Finset Point) (x y : Point) := insert y (A.erase x)

omit [Fintype Point] [Quad Point] in
theorem swapIn_move (u : A.card = 4) (m : x ∈ A) (n : y ∉ A) :
    Move A (swapIn A x y) x y := by
  have d : x ≠ y := by rintro rfl; contradiction
  have o : y ∉ A.erase x := fun t => n (mem_erase.mp t).2
  refine ⟨?_,m,by simp [swapIn,d],mem_insert_self _ _,n⟩
  refine touching_face (C:=A.erase x) ?_ ?_ (erase_subset _ _) (subset_insert _ _)
  · rw [swapIn,card_insert_of_notMem o,card_erase_of_mem m,u]
  · rw [card_erase_of_mem m,u]

theorem replacement (u : A.card = 4) (m : x ∈ A) (n : A ∉ design p) :
    ∃ y ∉ A, swapIn A x y ∈ design p := by
  obtain ⟨B,b,r⟩ := completion (A:=A.erase x) p (by rw [card_erase_of_mem m,u])
  have eq := u.trans ((design_laws p).2.1 B b).symm
  have t := touching_face eq (show (A.erase x).card+1 = A.card by rw [card_erase_of_mem m,u])
    (erase_subset _ _) r
  have d : A ≠ B := fun a => n (a.symm ▸ b)
  have f := naming eq d t
  have e : namePt A B = x :=
    by_contra fun a => f.notP (r (mem_erase.mpr ⟨a,f.fromU⟩))
  exact ⟨_,f.notU,by rw [swapIn,←e,←f.expand];exact b⟩

def tip (A : Finset Point) (p : Trial) (x : Point) :=
  if h : ∃ y ∉ A, swapIn A x y ∈ design p then h.choose else x

theorem tip_spec (u : A.card = 4) (m : x ∈ A) (n : A ∉ design p) :
    tip A p x ∉ A ∧ swapIn A x (tip A p x) ∈ design p := by
  have h := replacement u m n
  rw [tip,dif_pos h]
  exact h.choose_spec

theorem tip_eq (u : A.card = 4) (m : x ∈ A) (n : A ∉ design p)
    (out : y ∉ A) (good : swapIn A x y ∈ design p) : tip A p x = y := by
  obtain ⟨o,q⟩ := tip_spec u m n
  have d := (design_laws p).2.2 _ q _ good
  have e : swapIn A x (tip A p x) = swapIn A x y := by
    have s := (design_laws p).2.1
    refine d (touching_face ((s _ q).trans (s _ good).symm) (C:=A.erase x)
      ?_ (subset_insert _ _) (subset_insert _ _))
    rw [card_erase_of_mem m,u,s _ q]
  have v := (swapIn_move u m out).mem.mp (e ▸ (swapIn_move u m o).intoP)
  exact v.resolve_right fun a => o a.1

theorem tip_inj (u : A.card = 4) (n : A ∉ design p) : Set.InjOn (tip A p) A := by
  intro x i y j g
  obtain ⟨o,q⟩ := tip_spec u i n
  obtain ⟨_,r⟩ := tip_spec u j n
  rw [←g] at r
  by_contra d
  let T := insert (tip A p x) ((A.erase x).erase y)
  have ts : T.card = 3 := by
    have hh : tip A p x ∉ (A.erase x).erase y :=
      fun w => o (mem_erase.mp (mem_erase.mp w).2).2
    rw [show T = _ from rfl,card_insert_of_notMem hh,
      card_erase_of_mem (mem_erase.mpr ⟨Ne.symm d,j⟩),card_erase_of_mem i,u]
  have s := (design_laws p).2.1
  have sub : T ⊆ swapIn A y (tip A p x) :=
    by
      unfold T swapIn
      rw [erase_right_comm]
      exact insert_subset (mem_insert_self _ _) ((erase_subset _ _).trans (subset_insert _ _))
  have h := (design_laws p).2.2 _ q _ r (touching_face ((s _ q).trans (s _ r).symm)
    (by rw [ts,s _ q]) (insert_subset_insert _ (erase_subset _ _)) sub)
  exact (swapIn_move u i o).notP (h.symm ▸
    (swapIn_move u j o).mem.mpr (Or.inr ⟨i,d⟩))

end Order16

end Sauer.Links
