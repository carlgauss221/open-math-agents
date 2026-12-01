import Erdos1052Z11HighWeightNonseedSuppliers

namespace OMA.Erdos1052Z11TwoLargeNonbinaryFromBudget

open scoped BigOperators
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)

set_option maxRecDepth 10000
set_option maxHeartbeats 2800000

/-- Four nonseed places with a large aggregate weight force two large
primes outside the binary seed. If only one nonseed is large, its direct
successor supplier is also large and cannot divide the binary seed. -/
theorem two_large_nonbinary_of_budget {m C K L : ℕ} {G N : Finset ℕ}
    (hm4 : m % 4 = 2) (hmLo : 5006 ≤ m)
    (hNG : N ⊆ G) (hNCard : N.card ≤ 4) (hNonempty : N.Nonempty)
    (hBudget : m ≤ C + ∑ p ∈ N, padicValNat 2 (p + 1))
    (hLight : ∀ p ≤ L, padicValNat 2 (p + 1) ≤ K)
    (hMass : C + 4 * K < m) (hHeavy : C + 3 * K + (m / 4 + 6) ≤ m)
    (hPrime : ∀ p ∈ G, p.Prime) (hNoBinary : ∀ p ∈ N, ¬ p ∣ 2 ^ m + 1)
    (hNext : ∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) :
    ∃ R ⊆ G, R.card = 2 ∧ (∀ p ∈ R, L < p) ∧ (∀ p ∈ R, ¬ p ∣ 2 ^ m + 1) := by
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨r, hr, hMax⟩ := N.exists_max_image w hNonempty
  have hrLarge : L < r := by
    by_contra! hrSmall
    have hWeights : (∑ p ∈ N, w p) ≤ 4 * K := calc
      _ ≤ ∑ _p ∈ N, K := Finset.sum_le_sum fun p hp => (hMax p hp).trans (hLight r hrSmall)
      _ = N.card * K := by simp
      _ ≤ _ := Nat.mul_le_mul_right K hNCard
    change m ≤ C + ∑ p ∈ N, w p at hBudget
    omega
  have hPair : ∃ q ∈ G, r ≠ q ∧ L < q ∧ ¬ q ∣ 2 ^ m + 1 := by
    by_cases hOther : ∃ q ∈ N.erase r, L < q
    · obtain ⟨q, hq, hqLarge⟩ := hOther
      have hqN := Finset.mem_of_mem_erase hq
      exact ⟨q, hNG hqN, (Finset.ne_of_mem_erase hq).symm, hqLarge, hNoBinary q hqN⟩
    · have hRemainingCard : (N.erase r).card ≤ 3 := by
        rw [Finset.card_erase_of_mem hr]
        omega
      have hRemaining : (∑ p ∈ N.erase r, w p) ≤ 3 * K := calc
        _ ≤ ∑ _p ∈ N.erase r, K := Finset.sum_le_sum fun p hp =>
          hLight p (le_of_not_gt fun hpLarge => hOther ⟨p, hp, hpLarge⟩)
        _ = (N.erase r).card * K := by simp
        _ ≤ _ := Nat.mul_le_mul_right K hRemainingCard
      change m ≤ C + ∑ p ∈ N, w p at hBudget
      rw [← Finset.sum_erase_add N w hr] at hBudget
      have hrWeight : m / 4 + 6 ≤ w r := by omega
      obtain ⟨q, hqG, hqOrder, hqDvd⟩ := hNext r hr
      exact ⟨q, hqG, by omega, by omega, high_weight_nonseed_supplier_not_binary
        hm4 hmLo (hPrime r (hNG hr)).pos (hPrime q hqG) hqDvd hrWeight⟩
  obtain ⟨q, hqG, hrq, hqLarge, hqNoBinary⟩ := hPair
  refine ⟨{r, q}, Finset.insert_subset (hNG hr) (Finset.singleton_subset_iff.mpr hqG),
    Finset.card_pair hrq, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hrLarge
    · exact Finset.mem_singleton.mp hp ▸ hqLarge
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hNoBinary _ hr
    · exact Finset.mem_singleton.mp hp ▸ hqNoBinary

#print axioms two_large_nonbinary_of_budget

end OMA.Erdos1052Z11TwoLargeNonbinaryFromBudget
