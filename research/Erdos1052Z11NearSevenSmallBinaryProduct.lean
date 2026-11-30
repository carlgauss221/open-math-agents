import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11SmallBinarySupportThresholds
import Erdos1052Z11NearSevenBinaryIndexCatalogs

namespace OMA.Erdos1052Z11NearSevenSmallBinaryProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SmallBinarySupportRows (nearSmallBinarySupportRows)
open OMA.Erdos1052Z11SmallBinarySupportThresholds (core45_near_small_binary_support_threshold)
open OMA.Erdos1052Z11NearSevenBinaryIndexCatalogs (nearSingleSophieSevenBinaryIndices)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (nearFiveLargeHalfIndexPairs core45_near_five_large_half_index_pair_mem)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1024

/-- Seven small exterior primes outside the binary seed leave at most six
small binary divisors. At the three largest remaining indices they
determine the total exterior count. -/
theorem core45_near_counts_and_bounds_of_seven_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 →
      (∃ U : Finset ℕ, U ⊆ S ∧ U.card = 7 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
      padicValNat 2 n / 2 ∈ nearSingleSophieSevenBinaryIndices ∧
        padicValNat 2 n ≤ 6022 ∧ n.factorization 11 ≤ 14552 ∧
        (S ∩ Q).card ≤ 6 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 270 ∧
        (2897 ≤ padicValNat 2 n / 2 → T.card = 18 ∧ (S ∩ Q).card = 6) := by
  dsimp only
  intro hCount hG hSeven
  let T := ((n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))) \
    coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
  change T.card ≤ 18 at hCount
  change G.card ≤ 5 at hG
  change ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 7 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1 at hSeven
  change padicValNat 2 n / 2 ∈ nearSingleSophieSevenBinaryIndices ∧
    padicValNat 2 n ≤ 6022 ∧ n.factorization 11 ≤ 14552 ∧
    (S ∩ Q).card ≤ 6 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 270 ∧
        (2897 ≤ padicValNat 2 n / 2 → T.card = 18 ∧ (S ∩ Q).card = 6)
  obtain ⟨U, hUS, hUCard, hNo⟩ := hSeven
  have hGSize : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSub : S ∩ Q ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hNo p hpU
      ((Finset.mem_filter.mp hpQ).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))⟩
  have hSubCard := Finset.card_le_card hSub
  rw [Finset.card_sdiff_of_subset hUS, hUCard] at hSubCard
  obtain ⟨k, a, hRow, ha, _, hLower, hCardLower⟩ := core45_near_small_binary_support_threshold
    h hS hm4 he4 hb hCore hc hcD hCount hG
  change a < 45 * (S ∩ Q).card at hCardLower
  change 10 ^ a < (∏ p ∈ S ∩ Q, p) at hLower
  have hQCard : (S ∩ Q).card ≤ 6 := by omega
  have hHighCounts (hIndex : 2897 ≤ padicValNat 2 n / 2) :
      T.card = 18 ∧ (S ∩ Q).card = 6 := by
    have hRows : ∀ row ∈ nearSmallBinarySupportRows, 2897 ≤ row.1 → 234 ≤ row.2.2 := by
      decide +kernel
    have haLower : 234 ≤ a := hRows _ hRow hIndex
    omega
  have hUpper : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 270 := by
    have hProd := Finset.prod_le_pow_card (S ∩ Q) id (10 ^ 45)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2)
    calc
      _ ≤ (10 ^ 45) ^ (S ∩ Q).card := hProd
      _ ≤ (10 ^ 45) ^ 6 := Nat.pow_le_pow_right (by decide) hQCard
      _ = 10 ^ 270 := by rw [← pow_mul]
  have hs : padicValNat 2 n / 2 ≤ 3011 := by
    by_contra! hsHigh
    have hRows : ∀ row ∈ nearSmallBinarySupportRows, 3011 < row.1 → 277 ≤ row.2.2 := by
      decide +kernel
    have hPow : (10 : ℕ) ^ 277 ≤ 10 ^ a :=
      Nat.pow_le_pow_right (by decide) (hRows _ hRow hsHigh)
    exact (hPow.trans_lt hLower).not_ge (hUpper.trans (by decide +kernel : (10 : ℕ) ^ 270 ≤ 10 ^ 277))
  have hPair := core45_near_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hc hcD hCount hG
  rw [nearFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
  have heUpper := hPair.2.2
  have hsMem : padicValNat 2 n / 2 ∈ nearSingleSophieSevenBinaryIndices := by
    rw [nearSingleSophieSevenBinaryIndices, Finset.mem_filter]
    exact ⟨hPair.1.1, hs⟩
  exact ⟨hsMem, by omega, by omega, hQCard, hUpper, hHighCounts⟩

#print axioms core45_near_counts_and_bounds_of_seven_outside_binary

end OMA.Erdos1052Z11NearSevenSmallBinaryProduct
