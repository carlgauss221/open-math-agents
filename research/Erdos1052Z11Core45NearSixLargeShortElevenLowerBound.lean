import Erdos1052Z11Core45NearShortElevenFourPairs
import Erdos1052Z11NearFourPairSmallLinkShapes
import Erdos1052Z11NearFourPairLinkChecks
import Erdos1052Z11FarSixLargeMiddleElevenLowerBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45NearSixLargeShortElevenLowerBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45NearShortElevenFourPairs
  (nearShortElevenFourPairs core45_near_short_eleven_four_pairs
    core45_near_short_eleven_small_weight_le_of_links)
open OMA.Erdos1052Z11Core45NearShortElevenTenPairs (core45_short_eleven_half_le_of_small_weight)
open OMA.Erdos1052Z11LowElevenSuccessorWeight (shortElevenSmallFactorSuccessorWeightCutoff)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)

open OMA.Erdos1052Z11NearFourPairSmallLinkShapes (core45_saturated_small_seed_link_shapes)
open OMA.Erdos1052Z11NearFourPairLinkChecks (nearFourPairLinkIndices near_four_pair_link_not_dvd)
open OMA.Erdos1052Z11FarSixLargeMiddleElevenLowerBound (core45_far_six_large_eleven_ge_1198)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

private theorem checked_no_four_pairs :
    nearShortElevenFourPairs.filter
      (fun row => decide (row.2 ≤ 1077 + shortElevenSmallFactorSuccessorWeightCutoff row.1)) =
      [] := by decide +kernel

private theorem no_four_pairs_of_weight {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 727 → False := by
  intro P T S G e hCount hG heHi hW
  let s := padicValNat 2 n / 2
  have hPairs := core45_near_short_eleven_four_pairs h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  have hsNe := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hCut : s ≤ 1077 + shortElevenSmallFactorSuccessorWeightCutoff e :=
    core45_short_eleven_half_le_of_small_weight (M := 727) h hS hm4 he4 hb hCore
      hCount hG heHi hsNe hW
  have hMem : (e, s) ∈ nearShortElevenFourPairs.filter
      (fun row => decide (row.2 ≤ 1077 + shortElevenSmallFactorSuccessorWeightCutoff row.1)) :=
    List.mem_filter.mpr ⟨hPairs, decide_eq_true hCut⟩
  rw [checked_no_four_pairs] at hMem
  exact List.not_mem_nil hMem

private theorem orders_of_four_pairs {e s : ℕ} (hPair : (e, s) ∈ nearShortElevenFourPairs) :
    s.Prime ∧ (2, s) ∈ nearFourPairLinkIndices ∧
      (e / 2).Prime ∧ (11, e / 2) ∈ nearFourPairLinkIndices := by
  simp only [nearShortElevenFourPairs, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hPair
  rcases hPair with hPair | hPair | hPair | hPair
  all_goals obtain ⟨rfl, rfl⟩ := hPair
  all_goals norm_num [nearFourPairLinkIndices]

/-- At most twenty exteriors and exactly six large ones exclude the whole
near window below eleven exponent 1138. -/
theorem core45_near_six_large_eleven_ge_1138 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → 1138 ≤ e := by
  intro P T G e hCount hG
  by_contra! heHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let s := m / 2
  let t := e / 2
  have hPairs := core45_near_short_eleven_four_pairs h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  obtain ⟨hsPrime, hsIndex, htPrime, htIndex⟩ := orders_of_four_pairs hPairs
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have htOdd : Odd t := Nat.odd_iff.mpr (by dsimp only [t]; omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have heEq : 2 * t = e := by dsimp only [t]; omega
  have h5 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 727 := by
    apply core45_near_short_eleven_small_weight_le_of_links (L := 49)
      h hS hm4 he4 hb hCore hc hcD hCount hG heHi
    intro U hUS hcU hUHi hUCat hKR hRCard hSupply hCoverage r hr x hx hDvd
    by_contra! hWeight
    obtain ⟨a, k, j, F, H, ha, hrEq, hxEq, hF, hH, hrLo, hrHi, hxHi⟩ :=
      core45_saturated_small_seed_link_shapes h hS hm4 he4 hb hCore hc hcD
        hUS hcU hUHi hUCat hKR hRCard hSupply hCoverage hr hx hDvd hWeight
    obtain ⟨hxS, hxSeed⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hxS)
    have hxPrime := (hP x hxP).1
    have hxFloor := (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP x hxP hxOut).1
    have hxLo : 122 < x := (by decide : 122 < 25364273089539473407).trans_le hxFloor
    rcases hxSeed with hxB | hxE
    · have hxRaw : x ∣ 2 ^ m + 1 := hxB.trans (Nat.div_dvd_of_dvd h5)
      rw [← hmEq] at hxRaw
      have hOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed
        hxPrime (by omega) hsPrime hsOdd hxRaw
      exact near_four_pair_link_not_dvd hb hsIndex ha hrEq hF hxEq hH hrLo hrHi hxHi hOrder
        (by simpa only [Nat.add_comm] using hxRaw)
    · have hxRaw : x ∣ 1 + 11 ^ e := hxE.trans (Nat.div_dvd_of_dvd h122)
      rw [← heEq] at hxRaw
      have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed
        hxPrime (by omega) htPrime htOdd hxRaw
      exact near_four_pair_link_not_dvd hb htIndex ha hrEq hF hxEq hH hrLo hrHi hxHi hOrder hxRaw
  exact no_four_pairs_of_weight h hS hm4 he4 hb hCore hc hcD hCount hG heHi hW

/-- Both 45-prime cores require eleven exponent at least 1138 if there
are at most twenty exteriors, with exactly six above 10^45. -/
theorem core45_six_large_eleven_ge_1138 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → 1138 ≤ n.factorization 11 := by
  intro P T G hCount hG
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    exact core45_near_six_large_eleven_ge_1138 h hS hm4 he4 hb hCore hc hcD hCount hG
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    exact (by decide : 1138 ≤ 1198).trans
      (core45_far_six_large_eleven_ge_1198 h hS hm4 he4 hb hCore hAbsent hCount hG)

#print axioms core45_near_six_large_eleven_ge_1138
#print axioms core45_six_large_eleven_ge_1138

end OMA.Erdos1052Z11Core45NearSixLargeShortElevenLowerBound
