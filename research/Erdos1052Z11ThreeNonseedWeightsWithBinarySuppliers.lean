import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11ThreeNonseedWeightsWithBinarySuppliers

open scoped BigOperators

/-- When two of three nonseeds have direct binary suppliers, the total
weight is bounded by the remaining supplier's type. -/
theorem three_nonseed_weight_le_of_many_binary_suppliers
    {N B E : Finset ℕ} {s ell pairCap : ℕ} (source w : ℕ → ℕ)
    (hN : N.card = 3)
    (hSource : ∀ p ∈ N, p < source p ∧ source p ∈ N ∪ B ∪ E)
    (hDirect : 2 ≤ (N.filter (fun p => source p ∈ B)).card)
    (hLight : ∀ p ∈ N, source p ∈ B → w p ≤ s)
    (hEleven : ∀ p ∈ N, source p ∈ E → w p ≤ ell)
    (hPair : ∀ p ∈ N, ∀ q ∈ N, source p = q → source q ∈ B → w p + w q ≤ pairCap) :
    (∑ p ∈ N, w p) ≤ max (3 * s) (max (2 * s + ell) (s + pairCap)) := by
  let D := N.filter (fun p => source p ∈ B)
  change 2 ≤ D.card at hDirect
  have hD : D ⊆ N := Finset.filter_subset _ _
  have hDCard := Finset.card_le_card hD
  have hWeight (p : ℕ) (hp : p ∈ D) : w p ≤ s :=
    hLight p (hD hp) (Finset.mem_filter.mp hp).2
  have hDirectWeight : (∑ p ∈ D, w p) ≤ D.card * s := calc
    _ ≤ ∑ _p ∈ D, s := Finset.sum_le_sum hWeight
    _ = _ := by simp
  by_cases hAll : D.card = 3
  · have hEq : D = N := Finset.eq_of_subset_of_card_le hD (by omega)
    exact (show (∑ p ∈ N, w p) ≤ 3 * s by rw [← hEq, ← hAll]; exact hDirectWeight).trans
      (le_max_left _ _)
  have hDTwo : D.card = 2 := by omega
  have hRemain : (N \ D).card = 1 := by rw [Finset.card_sdiff_of_subset hD, hN, hDTwo]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hRemain
  have hrOutside : r ∈ N \ D := hr.symm ▸ Finset.mem_singleton_self r
  obtain ⟨hrN, hrNotD⟩ := Finset.mem_sdiff.mp hrOutside
  have hrNoB : source r ∉ B := fun hB => hrNotD (Finset.mem_filter.mpr ⟨hrN, hB⟩)
  have hSum := Finset.sum_sdiff (f := w) hD
  rw [hr, Finset.sum_singleton] at hSum
  obtain ⟨hAfter, hIn⟩ := hSource r hrN
  rcases Finset.mem_union.mp hIn with hNB | hE
  · have hqN := (Finset.mem_union.mp hNB).resolve_right hrNoB
    have hqD : source r ∈ D := by
      by_contra hqOut
      have hOutside : source r ∈ N \ D := Finset.mem_sdiff.mpr ⟨hqN, hqOut⟩
      exact hAfter.ne (Finset.mem_singleton.mp (hr ▸ hOutside)).symm
    have hPairWeight := hPair r hrN (source r) hqN rfl (Finset.mem_filter.mp hqD).2
    have hErase : (D.erase (source r)).card = 1 := by rw [Finset.card_erase_of_mem hqD, hDTwo]
    have hLastWeight : (∑ p ∈ D.erase (source r), w p) ≤ s := calc
      _ ≤ ∑ _p ∈ D.erase (source r), s := Finset.sum_le_sum fun p hp => hWeight p (Finset.mem_of_mem_erase hp)
      _ = _ := by simp [hErase]
    have hDirectSum := Finset.sum_erase_add D w hqD
    exact (show (∑ p ∈ N, w p) ≤ s + pairCap by omega).trans
      ((le_max_right (2 * s + ell) _).trans (le_max_right (3 * s) _))
  · have hrWeight := hEleven r hrN hE
    rw [hDTwo] at hDirectWeight
    exact (show (∑ p ∈ N, w p) ≤ 2 * s + ell by omega).trans
      ((le_max_left _ (s + pairCap)).trans (le_max_right (3 * s) _))

#print axioms three_nonseed_weight_le_of_many_binary_suppliers

end OMA.Erdos1052Z11ThreeNonseedWeightsWithBinarySuppliers
