import Erdos1052Z11SixLargeElevenSupplier
import Erdos1052Z11GeneralSupplierObstructions

namespace OMA.Erdos1052Z11TwoNonseedElevenChain

open scoped BigOperators
open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)

/-- With at most two nonseed primes, the largest successor valuation
forces a chain into an eleven-seed prime. -/
theorem eleven_successor_chain_of_two_nonseeds {m e : ℕ} {G : Finset ℕ}
    (hm : 5006 ≤ m) :
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let w : ℕ → ℕ := fun p => padicValNat 2 (p + 1)
    N.Nonempty → N.card ≤ 2 → m ≤ 1408 + ∑ p ∈ N, w p →
    (∀ p ∈ G, p.Prime ∧ p ≠ 2) →
    (∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) →
    (∀ r ∈ N, m / 3 ≤ w r → ∀ p ∈ G, r ∣ p + 1 → ¬ p ∣ 2 ^ m + 1) →
    (∀ p ∈ G, p ∣ 2 ^ m + 1 → p ≤ 2 ^ (m / 2 + 1)) →
    ∃ r ∈ N, ∃ y ∈ G, y ∣ 1 + 11 ^ e ∧ ShortSuccessorChain r y ∧
      (m - 1408) / 2 ≤ w r := by
  classical
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let w : ℕ → ℕ := fun p => padicValNat 2 (p + 1)
  change N.Nonempty → N.card ≤ 2 → m ≤ 1408 + ∑ p ∈ N, w p → _
  intro hNonempty hCount hBudget hPrime hNext hNoBinary hBinCap
  obtain ⟨r, hr, hMax⟩ := N.exists_max_image w hNonempty
  have hSumMax : (∑ p ∈ N, w p) ≤ 2 * w r := calc
    _ ≤ ∑ _p ∈ N, w r := Finset.sum_le_sum hMax
    _ = N.card * w r := by simp
    _ ≤ _ := Nat.mul_le_mul_right (w r) hCount
  have hrWeight : (m - 1408) / 2 ≤ w r := by omega
  have hrThreshold : m / 3 ≤ w r := by omega
  obtain ⟨q, hqG, hrq, hrDvd⟩ := hNext r hr
  by_cases hqE : q ∣ 1 + 11 ^ e
  · exact ⟨r, hr, q, hqG, hqE, Or.inl ⟨by omega, hrDvd⟩, hrWeight⟩
  have hqB : ¬ q ∣ 2 ^ m + 1 := hNoBinary r hr hrThreshold q hqG hrDvd
  have hq : q ∈ N := Finset.mem_filter.mpr ⟨hqG, hqB, hqE⟩
  have hrqNe : r ≠ q := by omega
  have hPairSubset : ({r, q} : Finset ℕ) ⊆ N :=
    Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hq)
  have hPair : N = ({r, q} : Finset ℕ) :=
    (Finset.eq_of_subset_of_card_le hPairSubset (by rwa [Finset.card_pair hrqNe])).symm
  have hPairBudget : m ≤ 1408 + (w r + w q) := by
    simpa only [hPair, Finset.sum_pair hrqNe] using hBudget
  obtain ⟨s, hsG, hqs, hqDvd⟩ := hNext q hq
  by_cases hsE : s ∣ 1 + 11 ^ e
  · exact ⟨r, hr, s, hsG, hsE,
      Or.inr (Or.inl ⟨q, by omega, by omega, hrDvd, hqDvd⟩), hrWeight⟩
  have hsB : ¬ s ∣ 2 ^ m + 1 := by
    intro hsB
    obtain ⟨hrPrime, hrTwo⟩ := hPrime r (Finset.mem_filter.mp hr).1
    have hWeight : m / 2 + 1 + 1 < w r + w q := by omega
    exact (hBinCap s hsG hsB).not_gt
      (two_nonseed_chain_exceeds_bounds hrPrime hrTwo hrDvd hqs hWeight)
  have hs : s ∈ N := Finset.mem_filter.mpr ⟨hsG, hsB, hsE⟩
  simp only [hPair, Finset.mem_insert, Finset.mem_singleton] at hs
  omega

#print axioms eleven_successor_chain_of_two_nonseeds

end OMA.Erdos1052Z11TwoNonseedElevenChain
