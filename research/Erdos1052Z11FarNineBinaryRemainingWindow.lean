import Erdos1052Z11FarNineBinarySeedNoSmallFactor
import Erdos1052Z11NearNineBinaryRemainingWindow
import Erdos1052Z11FarNineElevenRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineBinaryRemainingWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinarySeedNoSmallFactor (core45_far_nine_binary_seed_has_no_small_factor)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NearBinarySmallDivisorData (nearBinarySmallDivisorRows)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binary_small_divisor_of_row_check)
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions (excludedNearBinaryHalfIndices)
open OMA.Erdos1052Z11NearNineBinaryRemainingWindow
  (nearBinaryRemainingCandidates near_binary_remaining_candidates_card
    core45_near_nine_binary_half_in_remaining_window)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11FarNineElevenRemainingWindow
  (core45_far_nine_eleven_seed_large_support core45_nine_eleven_half_in_remaining_window)
open OMA.Erdos1052Z11NearNoSmallPrimeSeeds (core45_near_no_small_prime_seed_at_twenty)
open OMA.Erdos1052Z11NearElevenWideRemainingWindow (nearElevenWideRemainingCandidates)
open private mem_window from Erdos1052Z11NearNineBinaryRemainingWindow
open private large_seed_product from Erdos1052Z11NearNoSmallPrimeSeeds
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- The far normalized binary seed is the product of its large exterior factors. -/
theorem core45_far_nine_binary_seed_large_support {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    T.card ≤ 20 → G.card = 9 → (∏ p ∈ G.filter (fun p => p ∣ X), p) = X := by
  intro P T G X hCount hNine
  let Y := (1 + 11 ^ n.factorization 11) / 122
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hDiv : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hFive : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    (by decide : 5 ∣ (2 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index hm4 (by decide : Odd 1) (one_dvd _))
  have hXRaw : X ∣ 2 ^ padicValNat 2 n + 1 := Nat.div_dvd_of_dvd hFive
  have hAvoid := core45_far_nine_binary_seed_has_no_small_factor h hS hm4 he4 hb hCore hAbsent hCount hNine
  exact large_seed_product hPrime ((dvd_mul_right X Y).trans hDiv) (fun p hp hSmall hpX =>
    hAvoid p (Finset.mem_filter.mpr ⟨hp,hSmall⟩) (hpX.trans hXRaw))

/-- The direct divisor exclusions also apply to the far nine-large profile. -/
theorem core45_far_nine_binary_half_avoids_small_divisor_rows {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → padicValNat 2 n / 2 ∉ excludedNearBinaryHalfIndices := by
  intro P T G hCount hNine hListed
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  obtain ⟨⟨t,q⟩,hRow,hEq⟩ := List.mem_map.mp hListed
  change t = m / 2 at hEq
  change m % 4 = 2 at hm4
  have hm : 2 * t = m := by omega
  have htOdd : Odd t := Nat.odd_iff.mpr (by omega)
  obtain ⟨hqLo,hqHi,hqDvd⟩ := binary_small_divisor_of_row_check
    (nearBinarySmallDivisorRows.checked (t,q) hRow).2.2 htOdd
  have hProduct : (∏ p ∈ G.filter (fun p => p ∣ X), p) = X :=
    core45_far_nine_binary_seed_large_support h hS hm4 he4 hb hCore hAbsent hCount hNine
  have hPrime (p : ℕ) (hp : p ∈ G.filter (fun p => p ∣ X)) : p.Prime ∧ 10 ^ 45 < p := by
    obtain ⟨hpT,hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)),hpLarge⟩
  rw [hm] at hqDvd
  change q ∣ X at hqDvd
  rw [← hProduct] at hqDvd
  exact not_dvd_large_prime_product hPrime hqLo hqHi hqDvd

/-- The 3,565 surviving binary half-indices cover both nine-large profiles. -/
theorem core45_nine_binary_half_in_remaining_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      padicValNat 2 n / 2 ∈ nearBinaryRemainingCandidates := by
  intro P T G hCount hNine
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hClose
    exact core45_near_nine_binary_half_in_remaining_window h hS hm4 he4 hb hCore hc hcD hCount hNine
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c,hc,hcD⟩
    obtain ⟨hsPrime,hsLo,hsHi⟩ := core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount
    have hWindow := mem_window hsLo hsHi hsPrime
    have hExcluded := core45_far_nine_binary_half_avoids_small_divisor_rows h hS hm4 he4 hb hCore
      hAbsent hCount hNine
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hWindow,fun ht => hExcluded (List.mem_toFinset.mp ht)⟩

/-- With nine large exteriors, both normalized seeds factor over those exteriors. -/
theorem core45_nine_large_seed_support_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 20 → G.card = 9 →
      (∏ p ∈ G.filter (fun p => p ∣ X), p) = X ∧
      (∏ p ∈ G.filter (fun p => p ∣ Y), p) = Y := by
  intro P T G X Y hCount hNine
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hClose
    exact (core45_near_no_small_prime_seed_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine).2
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c,hc,hcD⟩
    exact ⟨core45_far_nine_binary_seed_large_support h hS hm4 he4 hb hCore hAbsent hCount hNine,
      core45_far_nine_eleven_seed_large_support h hS hm4 he4 hb hCore hAbsent hCount hNine⟩

/-- The two finite index sets apply together, independently of proximity of the core. -/
theorem core45_nine_seed_half_indices_in_remaining_windows {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      padicValNat 2 n / 2 ∈ nearBinaryRemainingCandidates ∧
      n.factorization 11 / 2 ∈ nearElevenWideRemainingCandidates := by
  intro P T G hCount hNine
  exact ⟨core45_nine_binary_half_in_remaining_window h hS hm4 he4 hb hCore hCount hNine,
    core45_nine_eleven_half_in_remaining_window h hS hm4 he4 hb hCore hCount hNine⟩

#print axioms core45_nine_large_seed_support_at_twenty
#print axioms core45_nine_seed_half_indices_in_remaining_windows

#print axioms core45_far_nine_binary_seed_large_support
#print axioms core45_far_nine_binary_half_avoids_small_divisor_rows
#print axioms core45_nine_binary_half_in_remaining_window
#print axioms near_binary_remaining_candidates_card

end OMA.Erdos1052Z11FarNineBinaryRemainingWindow
