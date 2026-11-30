import Erdos1052Z11NearEightSmallBinaryProduct
import Erdos1052Z11SmallBinarySupportThresholds

namespace OMA.Erdos1052Z11NearTenSmallBinaryProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearEightSmallBinaryProduct (core45_near_counts_and_bounds_of_eight_outside_binary)
open OMA.Erdos1052Z11SmallBinarySupportRows (nearSmallBinarySupportRows)
open OMA.Erdos1052Z11SmallBinarySupportThresholds (core45_near_small_binary_support_threshold)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (nearFiveLargeHalfIndexPairs core45_near_five_large_half_index_pair_mem)
open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (nearBinaryHalfIndices7851 nearElevenHalfIndices15669)
open OMA.Erdos1052Z11SupportIndexLists
  (nearBinaryIndexList near_binary_index_list_eq nearElevenIndexList
    near_eleven_index_list_eq near_eleven_index_list_nodup)
open OMA.Erdos1052Z11SupportIndexPairCounting (countPairRows)
open OMA.Erdos1052Z11SingleSophieBinaryPairCounts (filtered_supported_count_of_formula)
open OMA.Erdos1052Z11LargeSupportIndexCatalogs
  (restrictHalfIndexPairs nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

/-- Ten small exterior primes outside the binary seed leave exactly three
small binary divisors and force the smallest surviving binary half-index. -/
theorem core45_near_counts_and_bounds_of_ten_outside_binary {n b c : ℕ}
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
      (∃ U : Finset ℕ, U ⊆ S ∧ U.card = 10 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
      padicValNat 2 n = 5114 ∧ n.factorization 11 ≤ 12978 ∧
        T.card = 18 ∧ G.card = 5 ∧ (S ∩ Q).card = 3 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 135 ∧
        (∀ U : Finset ℕ, U ⊆ S → U.card = 10 →
          (∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1) → S \ U = S ∩ Q) := by
  dsimp only
  intro hCount hG hTen
  let T := ((n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))) \
    coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
  change T.card ≤ 18 at hCount
  change G.card ≤ 5 at hG
  change ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 10 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1 at hTen
  change padicValNat 2 n = 5114 ∧ n.factorization 11 ≤ 12978 ∧
    T.card = 18 ∧ G.card = 5 ∧ (S ∩ Q).card = 3 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 135 ∧
    (∀ U : Finset ℕ, U ⊆ S → U.card = 10 →
      (∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1) → S \ U = S ∩ Q)
  obtain ⟨U, hUS, hUCard, hNo⟩ := hTen
  have hEight : ∃ V : Finset ℕ, V ⊆ S ∧ V.card = 8 ∧
      ∀ p ∈ V, ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨V, hVU, hVCard⟩ := Finset.exists_subset_card_eq (show 8 ≤ U.card by omega)
    exact ⟨V, hVU.trans hUS, hVCard, fun p hp => hNo p (hVU hp)⟩
  obtain ⟨_, _, _, _, _, hQMin, _⟩ :=
    core45_near_counts_and_bounds_of_eight_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG hEight
  change 3 ≤ (S ∩ Q).card at hQMin
  have hGSize : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSub (V : Finset ℕ) (hNoV : ∀ p ∈ V, ¬ p ∣ 2 ^ padicValNat 2 n + 1) :
      S ∩ Q ⊆ S \ V := by
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpV => hNoV p hpV
      ((Finset.mem_filter.mp hpQ).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))⟩
  have hSubCard := Finset.card_le_card (hSub U hNo)
  rw [Finset.card_sdiff_of_subset hUS, hUCard] at hSubCard
  have hQCard : (S ∩ Q).card = 3 := by omega
  have hSCard : S.card = 13 := by omega
  have hTCard : T.card = 18 := by omega
  have hGCard : G.card = 5 := by omega
  obtain ⟨k, a, hRow, _, _, _, hCardLower⟩ :=
    core45_near_small_binary_support_threshold h hS hm4 he4 hb hCore hc hcD hCount hG
  change a < 45 * (S ∩ Q).card at hCardLower
  have hRows : ∀ row ∈ nearSmallBinarySupportRows, 2557 ≤ row.1 ∧
      (2557 < row.1 → 142 ≤ row.2.2) := by
    decide +kernel
  obtain ⟨hsLower, hsToA⟩ := hRows _ hRow
  have hs : padicValNat 2 n / 2 = 2557 := by
    by_contra! hsNe
    have ha : 142 ≤ a := hsToA (by omega)
    omega
  have hPair := core45_near_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hc hcD hCount hG
  rw [nearFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
  have heUpper := hPair.2.2
  change 104139 * (n.factorization 11 / 2) < 180618 * (padicValNat 2 n / 2) + 213949997 at heUpper
  rw [hs] at heUpper
  have hProduct : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 135 := by
    calc
      _ ≤ (10 ^ 45) ^ (S ∩ Q).card :=
        Finset.prod_le_pow_card (S ∩ Q) id (10 ^ 45)
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2)
      _ = 10 ^ 135 := by rw [hQCard, ← pow_mul]
  refine ⟨by omega, by omega, hTCard, hGCard, hQCard, hProduct, ?_⟩
  intro V hVS hVCard hNoV
  have hVComplement := Finset.card_sdiff_of_subset hVS
  rw [hSCard, hVCard] at hVComplement
  exact (Finset.eq_of_subset_of_card_le (hSub V hNoV) (by omega)).symm

private theorem first_binary_row_eq :
    ([2557] : List ℕ).toFinset = nearBinaryHalfIndices7851.filter (fun s => s ≤ 2557) := by
  calc
    _ = (nearBinaryIndexList.filter (fun s => decide (s ≤ 2557))).toFinset := by decide +kernel
    _ = _ := by simp only [List.toFinset_filter, decide_eq_true_eq, near_binary_index_list_eq]

private theorem first_supported_pair_count (cap : ℕ) (lower : ℕ → ℕ) :
    ((restrictHalfIndexPairs nearFiveLargeHalfIndexPairs cap lower).filter
      (fun st => st.1 = 2557)).card = countPairRows [2557] nearElevenIndexList 213949997 cap lower := by
  have hFilter :
      (restrictHalfIndexPairs nearFiveLargeHalfIndexPairs cap lower).filter (fun st => st.1 = 2557) =
      (restrictHalfIndexPairs nearFiveLargeHalfIndexPairs cap lower).filter (fun st => st.1 ≤ 2557) := by
    ext st
    simp only [Finset.mem_filter, restrictHalfIndexPairs, nearFiveLargeHalfIndexPairs, Finset.mem_product]
    constructor
    · rintro ⟨hPair, hEq⟩
      exact ⟨hPair, hEq.le⟩
    · rintro ⟨hPair, hLe⟩
      have hIndex : st.1 ∈ nearBinaryHalfIndices7851.filter (fun s => s ≤ 2557) :=
        Finset.mem_filter.mpr ⟨hPair.1.1.1, hLe⟩
      rw [← first_binary_row_eq, List.mem_toFinset] at hIndex
      exact ⟨hPair, by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hIndex⟩
  rw [hFilter]
  exact filtered_supported_count_of_formula (pairs := nearFiveLargeHalfIndexPairs)
    (B := nearBinaryHalfIndices7851) (E := nearElevenHalfIndices15669)
    (binary := [2557]) (eleven := nearElevenIndexList)
    (cut := 2557) (offset := 213949997) (cap := cap) (lower := lower)
    rfl first_binary_row_eq near_eleven_index_list_eq (by decide) near_eleven_index_list_nodup

/-- Exact pair counts for the two close support cases at binary half-index 2557. -/
theorem near_single_sophie_first_binary_pair_counts :
    (nearTwoBinaryOneElevenPairs.filter (fun st => st.1 = 2557)).card = 243 ∧
    (nearThreeBinaryOneElevenPairs.filter (fun st => st.1 = 2557)).card = 239 := by
  have hTwo : countPairRows [2557] nearElevenIndexList 213949997 21034
      (fun s => 2 * s - s / 2 - 1870) = 243 := by decide +kernel
  have hThree : countPairRows [2557] nearElevenIndexList 213949997 20608
      (fun s => 2 * s - 1859) = 239 := by decide +kernel
  unfold nearTwoBinaryOneElevenPairs nearThreeBinaryOneElevenPairs
  exact ⟨(first_supported_pair_count 21034 (fun s => 2 * s - s / 2 - 1870)).trans hTwo,
    (first_supported_pair_count 20608 (fun s => 2 * s - 1859)).trans hThree⟩

#print axioms core45_near_counts_and_bounds_of_ten_outside_binary
#print axioms near_single_sophie_first_binary_pair_counts

end OMA.Erdos1052Z11NearTenSmallBinaryProduct
