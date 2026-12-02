import Erdos1052Z11NearElevenWidePrimeCountTotal
import Erdos1052Z11NearElevenExcludedPrimeWideWindow
import Erdos1052Z11NineLargeElevenHalfPrimeAtTwenty
import Erdos1052Z11NearNineElevenSmallDivisorExclusions
import Erdos1052Z11NearSingleElevenRefinedAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenWideRemainingWindow

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck
  (nearElevenWidePrimeRange mem_near_eleven_wide_prime_range near_eleven_wide_prime_range_nodup)
open OMA.Erdos1052Z11NearElevenWidePrimeCounts (eleven_wide_prime_total)
open OMA.Erdos1052Z11NearElevenExcludedPrimeWideWindow (eleven_excluded_index_in_wide_window)
open OMA.Erdos1052Z11NearNineElevenSmallDivisorExclusions
  (excludedNearElevenHalfIndices excluded_near_eleven_half_indices_size
    core45_near_nine_eleven_half_avoids_small_divisor_rows)
open OMA.Erdos1052Z11NineLargeElevenHalfPrimeAtTwenty (core45_nine_large_eleven_half_prime_at_twenty)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_bounds_at_twenty_refined)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open Erdos1052ElevenExponentExclusions (ProductPerfect eleven_half_prime_dvd_ge_191)
open private finset_difference_card_of_list_lengths from Erdos1052Z11NearSingleElevenRefinedAtTwenty

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- All prime half-indices allowed by the common eleven exponent bounds. -/
def elevenWidePrimeWindow : List ℕ := nearElevenWidePrimeRange 191 245627

private theorem mem_prime_window {t : ℕ} (htLo : 191 ≤ t) (htHi : t ≤ 245817) (htPrime : t.Prime) :
    t ∈ elevenWidePrimeWindow :=
  (mem_near_eleven_wide_prime_range htHi).mpr ⟨htLo,by omega,htPrime⟩

private theorem excluded_subset_window :
    excludedNearElevenHalfIndices.toFinset ⊆ elevenWidePrimeWindow.toFinset := by
  intro t ht
  obtain ⟨htLo,htHi,htPrime⟩ := eleven_excluded_index_in_wide_window (List.mem_toFinset.mp ht)
  exact List.mem_toFinset.mpr (mem_prime_window htLo htHi htPrime)

/-- The prime half-indices that survive the checked direct-divisor obstructions. -/
def nearElevenWideRemainingCandidates : Finset ℕ :=
  elevenWidePrimeWindow.toFinset \ excludedNearElevenHalfIndices.toFinset

theorem near_eleven_wide_remaining_candidates_card : nearElevenWideRemainingCandidates.card = 13337 :=
  finset_difference_card_of_list_lengths (A := elevenWidePrimeWindow) (B := excludedNearElevenHalfIndices)
    (a := 21656) (b := 8319) excluded_subset_window (near_eleven_wide_prime_range_nodup 191 245627)
    excluded_near_eleven_half_indices_size.2 eleven_wide_prime_total excluded_near_eleven_half_indices_size.1

/-- The common prime window covers the eleven half-index in the nine-large profile. -/
theorem core45_nine_eleven_half_in_wide_prime_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → n.factorization 11 / 2 ∈ elevenWidePrimeWindow := by
  intro P T G hCount hNine
  let t := n.factorization 11 / 2
  have htPrime : t.Prime := core45_nine_large_eleven_half_prime_at_twenty h hS hm4 he4 hb hCore hCount hNine
  have heCap := (core45_bounds_at_twenty_refined h hS hm4 he4 hb hCore hCount).2.1
  have htHi : t ≤ 245817 := by dsimp only [t]; omega
  have hProduct : ProductPerfect n := ⟨prod_eq_two_mul h,h.2⟩
  have hNo13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
  have htLo : 191 ≤ t :=
    eleven_half_prime_dvd_ge_191 hProduct hS he4 hm4 hNo13 htPrime (dvd_refl t)
  exact mem_prime_window htLo htHi htPrime

/-- The close case belongs to the exact remaining set for every large eleven-seed factor count. -/
theorem core45_near_nine_eleven_half_in_wide_remaining {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → n.factorization 11 / 2 ∈ nearElevenWideRemainingCandidates := by
  intro P T G hCount hNine
  have hWindow := core45_nine_eleven_half_in_wide_prime_window h hS hm4 he4 hb hCore hCount hNine
  have hExcluded := core45_near_nine_eleven_half_avoids_small_divisor_rows
    h hS hm4 he4 hb hCore hc hcD hCount hNine
  exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hWindow,fun ht => hExcluded (List.mem_toFinset.mp ht)⟩

#print axioms near_eleven_wide_remaining_candidates_card
#print axioms core45_nine_eleven_half_in_wide_prime_window
#print axioms core45_near_nine_eleven_half_in_wide_remaining

end OMA.Erdos1052Z11NearElevenWideRemainingWindow
