import Erdos1052Z11NearSixLargeSevenSmallWeight
import Erdos1052Z11NearSixthShortSeedExclusions
import Erdos1052Z11Core45SixLargeShortElevenBinaryCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixLargeShortSeedPrefixBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthTable)
open OMA.Erdos1052Z11NearSixLargeSevenSmallWeight (core45_near_six_large_seven_small_weight_with_catalog)
open OMA.Erdos1052Z11NearSixthShortSeedExclusions (nearSixthShortSeedIndices near_sixth_short_seed_not_dvd_of_shape)
open OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases
  (shortElevenBinaryPairs core45_six_large_short_eleven_binary_cases)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11SixLargeSmallBinaryCertificate (near_six_large_small_binary_not_dvd)
open OMA.Erdos1052Z11NearFiveElevenOrderChecks (near_five_catalog_gt_122 near_five_catalog_eleven_not_dvd)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private index_data from Erdos1052Z11NearSixthShortSeedExclusions
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private weight_le_of_disjoint_prefix from Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1024

private theorem short_seed_index_projections {e s : ℕ} (hPair : (e, s) ∈ shortElevenBinaryPairs) :
    (2, s) ∈ nearSixthShortSeedIndices ∧ (11, e / 2) ∈ nearSixthShortSeedIndices ∧
      191 ≤ e / 2 ∧ e / 2 ≤ 457 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : shortElevenBinaryPairs.all (fun row =>
    decide ((2, row.2) ∈ nearSixthShortSeedIndices ∧ (11, row.1 / 2) ∈ nearSixthShortSeedIndices ∧
      191 ≤ row.1 / 2 ∧ row.1 / 2 ≤ 457)) = true) (e, s) hPair)

private theorem eleven_quotient_dvd_raw {e : ℕ} (he4 : e % 4 = 2) :
    (1 + (11 : ℕ) ^ e) / 122 ∣ 1 + 11 ^ e := by
  apply Nat.div_dvd_of_dvd
  rw [Nat.add_comm 1]
  exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
    (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))

/-- In the short eleven window the seven small close-profile exteriors
of total binary successor weight at most 478 avoid both normalized seeds. -/
theorem core45_near_six_large_seven_small_outside_short_seeds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 6 → e < 1138 → ∃ A ⊆ S, A.card = 7 ∧
      (∀ p ∈ A, p < (2 : ℕ) ^ 96) ∧ (∑ p ∈ A, padicValNat 2 (p + 1)) ≤ 478 ∧
      (∀ p ∈ A, (¬ p ∣ X) ∧ (¬ p ∣ Y)) := by
  intro P T S G m e X Y hCount hG heHi
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨A, hAS, hACard, hAHi, hAWeight, hCatalog⟩ :=
    core45_near_six_large_seven_small_weight_with_catalog h hS hm4 he4 hb hCore hc hcD hCount hG
  have hPair := (core45_six_large_short_eleven_binary_cases h hS hm4 he4 hb hCore hCount hG heHi).1
  obtain ⟨hsIndex, htIndex, htLo, htHi⟩ := short_seed_index_projections hPair
  have hsCatalog := (List.mem_filter.mp
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).1).1
  have hsPrime := (index_data hsIndex).2.1
  obtain ⟨_, htPrime, htOdd⟩ := index_data htIndex
  have hmEq : 2 * (m / 2) = m := by omega
  have heEq : 2 * (e / 2) = e := by omega
  have rawX {p : ℕ} (hp : p ∣ X) : p ∣ 2 ^ (2 * (m / 2)) + 1 := by
    rw [hmEq]
    exact hp.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have rawY {p : ℕ} (hp : p ∣ Y) : p ∣ 1 + 11 ^ (2 * (e / 2)) := by
    rw [heEq]
    exact hp.trans (eleven_quotient_dvd_raw he4)
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  refine ⟨A, hAS, hACard, hAHi, hAWeight, ?_⟩
  intro p hpA
  have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hAS hpA)).1).1
  have hpPrime := (hP p hpP).1
  rcases hCatalog p hpA with hEarlier | ⟨hpLo, hShape⟩
  · refine ⟨?_, ?_⟩
    · intro hp
      exact near_six_large_small_binary_not_dvd hpPrime hsPrime hsCatalog hb hc
        (by simpa only [beforeSixthTable, List.mem_toFinset] using hEarlier) (rawX hp)
    · intro hp
      have hpLo := near_five_catalog_gt_122 hb hc hEarlier
      have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime (by omega)
        htPrime (Nat.odd_iff.mpr htOdd) (rawY hp)
      exact near_five_catalog_eleven_not_dvd hb hc hEarlier htPrime htLo (by omega) hOrder (rawY hp)
  · refine ⟨?_, ?_⟩
    · intro hp
      exact near_sixth_short_seed_not_dvd_of_shape hb hc hsIndex hpPrime hpLo (hAHi p hpA)
        hShape (rawX hp)
    · intro hp
      exact near_sixth_short_seed_not_dvd_of_shape hb hc htIndex hpPrime hpLo (hAHi p hpA)
        hShape (by simpa only [Nat.add_comm] using rawY hp)

/-- The seven-prime prefix leaves at most seven other small exteriors.
Every small seed factor in those positions contributes binary weight one. -/
theorem core45_near_six_large_short_eleven_joint_prefix_weight_budget {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let U := S.filter (fun p => p ∣ Y)
    let V := S.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      (∑ p ∈ S, padicValNat 2 (p + 1)) + 149 * (U.card + V.card) ≤ 1528 := by
  intro P T S G m e X Y U V hCount hG heHi
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨A, hAS, hACard, _, hAWeight, hAvoid⟩ :=
    core45_near_six_large_seven_small_outside_short_seeds h hS hm4 he4 hb hCore hc hcD hCount hG heHi
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hVS : V ⊆ S := Finset.filter_subset _ _
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun p hpU hpV => by
    have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
    have hDvd := Nat.dvd_gcd (Finset.mem_filter.mp hpV).2 (Finset.mem_filter.mp hpU).2
    rw [hCoprime.gcd_eq_one] at hDvd
    exact (hP p (hSP (hUS hpU))).1.ne_one (Nat.dvd_one.mp hDvd)
  have hSep : Disjoint A (U ∪ V) := Finset.disjoint_left.mpr fun p hpA hp =>
    (Finset.mem_union.mp hp).elim
      (fun hpU => (hAvoid p hpA).2 (Finset.mem_filter.mp hpU).2)
      (fun hpV => (hAvoid p hpA).1 (Finset.mem_filter.mp hpV).2)
  have hSeedWeight (p : ℕ) (hp : p ∈ U ∪ V) : padicValNat 2 (p + 1) = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP ((Finset.union_subset hUS hVS) hp))
    rcases Finset.mem_union.mp hp with hpU | hpV
    · have hpRaw := (Finset.mem_filter.mp hpU).2.trans (eleven_quotient_dvd_raw he4)
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpRaw)
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        ((Finset.mem_filter.mp hpV).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hSmall (p : ℕ) (hp : p ∈ S) : padicValNat 2 (p + 1) ≤ 150 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2) (by decide +kernel)
  have hBound := weight_le_of_disjoint_prefix hAS (Finset.union_subset hUS hVS) hSep
    (small_card_le_fourteen hCount hG) hAWeight hSeedWeight hSmall
  rw [hACard, Finset.card_union_of_disjoint hUV] at hBound
  exact hBound

#print axioms core45_near_six_large_seven_small_outside_short_seeds
#print axioms core45_near_six_large_short_eleven_joint_prefix_weight_budget

end OMA.Erdos1052Z11NearSixLargeShortSeedPrefixBudget
