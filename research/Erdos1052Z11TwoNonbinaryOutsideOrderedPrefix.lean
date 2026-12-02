import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11TwoNonbinaryOutsideOrderedPrefix

open scoped BigOperators

/-- A weight budget forces two nonbinary primes outside an ordered prefix.
If just one nonseed is outside, its weight forces a larger nonbinary supplier. -/
theorem two_nonbinary_outside_of_weighted_ordered_prefix
    {G U N B : Finset ℕ} {m cut offset fullWeight restWeight : ℕ} (w : ℕ → ℕ)
    (hNG : N ⊆ G) (hNotB : ∀ r ∈ N, r ∉ B)
    (hOrder : ∀ p ∈ U, ∀ q ∈ G \ U, p < q)
    (hBudget : m ≤ offset + ∑ p ∈ N, w p) (hCut : cut ≤ m)
    (hFull : offset + fullWeight < cut)
    (hHeavy : offset + restWeight + (cut / 4 + 6) ≤ cut)
    (hFullInside : N ⊆ U → (∑ p ∈ N, w p) ≤ fullWeight)
    (hRestInside : (N \ U).card = 1 → (∑ p ∈ N ∩ U, w p) ≤ restWeight)
    (hSupplier : ∀ r ∈ N, m / 4 + 6 ≤ w r → ∃ q ∈ G, r < q ∧ q ∉ B) :
    ∃ Z ⊆ G \ U, Z.card = 2 ∧ ∀ p ∈ Z, p ∉ B := by
  have hOutside : N \ U ⊆ G \ U := fun _ hp =>
    Finset.mem_sdiff.mpr ⟨hNG (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
  by_cases hTwo : 2 ≤ (N \ U).card
  · obtain ⟨Z, hZ, hCard⟩ := Finset.exists_subset_card_eq hTwo
    exact ⟨Z, hZ.trans hOutside, hCard, fun p hp => hNotB p (Finset.mem_sdiff.mp (hZ hp)).1⟩
  have hNonempty : (N \ U).Nonempty := by
    by_contra hEmpty
    have hInside : N ⊆ U := by
      intro p hp
      by_contra hpU
      exact hEmpty ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpU⟩⟩
    have hWeight := hFullInside hInside
    omega
  have hOne : (N \ U).card = 1 := by
    have hPositive := Finset.card_pos.mpr hNonempty
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hOne
  have hrOutside : r ∈ N \ U := hr.symm ▸ Finset.mem_singleton_self r
  have hrN := (Finset.mem_sdiff.mp hrOutside).1
  have hDifference : N \ (N ∩ U) = N \ U := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, fun hpU => h.2 ⟨h.1, hpU⟩⟩,
      fun h => ⟨h.1, fun hp => h.2 hp.2⟩⟩
  have hSum := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : N ∩ U ⊆ N)
  rw [hDifference, hr, Finset.sum_singleton] at hSum
  have hRemaining := hRestInside hOne
  have hrHeavy : m / 4 + 6 ≤ w r := by omega
  obtain ⟨q, hqG, hAfter, hqNotB⟩ := hSupplier r hrN hrHeavy
  have hqOutside : q ∈ G \ U := Finset.mem_sdiff.mpr
    ⟨hqG, fun hqU => hAfter.not_gt (hOrder q hqU r (hOutside hrOutside))⟩
  refine ⟨{r, q}, Finset.insert_subset (hOutside hrOutside) (Finset.singleton_subset_iff.mpr hqOutside),
    Finset.card_pair hAfter.ne, ?_⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hNotB _ hrN
  · rw [Finset.mem_singleton.mp hp]
    exact hqNotB

#print axioms two_nonbinary_outside_of_weighted_ordered_prefix

end OMA.Erdos1052Z11TwoNonbinaryOutsideOrderedPrefix
