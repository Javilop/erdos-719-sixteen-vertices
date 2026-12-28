import ShortChain

/- Joint reduction for the fourteen-, fifteen- and sixteen-point statements.
   No finite enumeration is imported as an axiom. -/
set_option autoImplicit false
open Finset Sauer.Small
namespace Sauer.Links

/-- At threshold ten, discarding the lower bound on the test matching
    makes the Rich condition sufficient. -/
theorem stable_ten_of_rich {α : Type*} [LinearOrder α]
    {G : Family α} (rich : Rich G) : StableAt 10 G := by
  intro J sub pk cheap _
  obtain ⟨K,s,t,k,irr⟩ := rich J sub pk cheap
  exact ⟨K,s,t,k,fun M a b c _ => irr M a b c⟩

/-- The order-independent rows at p = 15 and the first row at p = 10
    supply the entire earlier link table. -/
theorem link_of_deletion (del : DeletionCheck) : LinkGraphCheck := by
  intro G sz ne irr
  dsimp only
  intro cap
  have table := del 12 (Or.inl rfl) G sz ne irr (by omega)
  have f := table 15 (by decide) (by decide) (fun h => False.elim (by omega))
  have five := f.five
  have small := f.base
  have mid := f.middle
  refine ⟨five, ?_, ?_, ?_⟩
  · by_cases s : 6 ≤ (pts G).card
    · have h := mid s cap
      omega
    · omega
  · exact fun u _ => mid u cap
  · intro rich
    have g := table 10 (by decide) (by decide) (fun _ => stable_ten_of_rich rich)
    exact (g.first (by decide) cap).trans (Nat.le_add_right _ _)

/-- Exact equivalence, including the direction from the reduced input list. -/
theorem inputs_iff_three : Inputs ↔ NineCheck ∧ CutGraphCheck ∧ DeletionCheck := by
  constructor
  · intro h
    exact ⟨h.nine,h.cut,h.del⟩
  · rintro ⟨nine,cut,del⟩
    exact ⟨nine,link_of_deletion del,cut,del⟩

/-- The small-packing exclusions are the four named ranges of the
    nine-row calculation. The last two arguments concern ordinary graphs. -/
theorem inputs_from_ranges (base : Short.BaseCases) (eight : Short.RemainingEight)
    (low : Short.LowNine) (high : Short.HighNine)
    (cut : CutGraphCheck) (del : DeletionCheck) : Inputs := by
  exact inputs_iff_three.mpr ⟨Short.ordinary base eight low high,cut,del⟩

/-- All orders through sixteen in rank three, with the six finite obligations
    exposed. Includes every family, even outside the unconditional dense cases. -/
theorem through_sixteen_from_ranges (base : Short.BaseCases) (eight : Short.RemainingEight)
    (low : Short.LowNine) (high : Short.HighNine)
    (cut : CutGraphCheck) (del : DeletionCheck) :
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))), n ≤ 16 →
    H.IsUniform 3 → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 3 (3 + 1) := by
  exact through_sixteen_points (inputs_from_ranges base eight low high cut del)

/-- The same checks also cover the packing-twenty statement in every rank at least three. -/
theorem twenty_from_ranges (base : Short.BaseCases) (eight : Short.RemainingEight)
    (low : Short.LowNine) (high : Short.HighNine)
    (cut : CutGraphCheck) (del : DeletionCheck) :
    ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ M ⊆ simplices H r, Packed M → M.card ≤ 20) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  exact with_twenty (inputs_from_ranges base eight low high cut del)

end Sauer.Links
