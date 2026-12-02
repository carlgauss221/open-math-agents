import Erdos1052Z11FarNineElevenSeedNoSmallFactor
import Erdos1052Z11NearElevenWideRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineElevenRemainingWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineElevenSeedNoSmallFactor (core45_far_nine_eleven_seed_has_no_small_factor)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NearElevenSmallDivisorData (nearElevenSmallDivisorRows)
open OMA.Erdos1052Z11NearElevenSmallDivisorCheck (eleven_small_divisor_of_row_check)
open OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions (excludedNearElevenHalfIndices)
open OMA.Erdos1052Z11NearElevenWideRemainingWindow
  (nearElevenWideRemainingCandidates near_eleven_wide_remaining_candidates_card
    core45_nine_eleven_half_in_wide_prime_window core45_near_nine_eleven_half_in_wide_remaining)
open private large_seed_product from Erdos1052Z11NearNoSmallPrimeSeeds
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- The far normalized eleven seed is the product of its large exterior factors. -/
theorem core45_far_nine_eleven_seed_large_support {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 20 → G.card = 9 → (∏ p ∈ G.filter (fun p => p ∣ Y), p) = Y := by
  intro P T G Y hCount hNine
  let X := (2 ^ padicValNat 2 n + 1) / 5
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hDiv : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have h122 : 122 ∣ 1 + 11 ^ n.factorization 11 := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : Y ∣ 1 + 11 ^ n.factorization 11 := Nat.div_dvd_of_dvd h122
  have hAvoid := core45_far_nine_eleven_seed_has_no_small_factor h hS hm4 he4 hb hCore hAbsent hCount hNine
  exact large_seed_product hPrime ((dvd_mul_left Y X).trans hDiv) (fun p hp hSmall hpY =>
    hAvoid p (Finset.mem_filter.mpr ⟨hp,hSmall⟩) (hpY.trans hYRaw))

/-- The direct divisor exclusions also apply to the far nine-large profile. -/
theorem core45_far_nine_eleven_half_avoids_small_divisor_rows {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → n.factorization 11 / 2 ∉ excludedNearElevenHalfIndices := by
  intro P T G hCount hNine hListed
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  obtain ⟨⟨t,q⟩,hRow,hEq⟩ := List.mem_map.mp hListed
  change t = e / 2 at hEq
  change e % 4 = 2 at he4
  have he : 2 * t = e := by omega
  have htOdd : Odd t := Nat.odd_iff.mpr (by omega)
  obtain ⟨hqLo,hqHi,hqDvd⟩ := eleven_small_divisor_of_row_check
    (nearElevenSmallDivisorRows.checked (t,q) hRow).2.2 htOdd
  have hProduct : (∏ p ∈ G.filter (fun p => p ∣ Y), p) = Y :=
    core45_far_nine_eleven_seed_large_support h hS hm4 he4 hb hCore hAbsent hCount hNine
  have hPrime (p : ℕ) (hp : p ∈ G.filter (fun p => p ∣ Y)) : p.Prime ∧ 10 ^ 45 < p := by
    obtain ⟨hpT,hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)),hpLarge⟩
  rw [he] at hqDvd
  change q ∣ Y at hqDvd
  rw [← hProduct] at hqDvd
  exact not_dvd_large_prime_product hPrime hqLo hqHi hqDvd

/-- The 13,337 surviving half-indices cover both nine-large profiles. -/
theorem core45_nine_eleven_half_in_remaining_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      n.factorization 11 / 2 ∈ nearElevenWideRemainingCandidates := by
  intro P T G hCount hNine
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hClose
    exact core45_near_nine_eleven_half_in_wide_remaining h hS hm4 he4 hb hCore hc hcD hCount hNine
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c,hc,hcD⟩
    have hWindow := core45_nine_eleven_half_in_wide_prime_window h hS hm4 he4 hb hCore hCount hNine
    have hExcluded := core45_far_nine_eleven_half_avoids_small_divisor_rows h hS hm4 he4 hb hCore
      hAbsent hCount hNine
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hWindow,fun ht => hExcluded (List.mem_toFinset.mp ht)⟩

#print axioms core45_far_nine_eleven_seed_large_support
#print axioms core45_far_nine_eleven_half_avoids_small_divisor_rows
#print axioms core45_nine_eleven_half_in_remaining_window
#print axioms near_eleven_wide_remaining_candidates_card

end OMA.Erdos1052Z11FarNineElevenRemainingWindow
