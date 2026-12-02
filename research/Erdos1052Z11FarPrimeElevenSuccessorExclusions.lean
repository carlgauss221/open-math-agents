import Erdos1052Z11FarLastSmallSeedRowCoverage
import Erdos1052Z11FarPrimeElevenCoreOnlyRows
import Erdos1052Z11FarPrimeElevenNoCoreRows
import Erdos1052Z11FarPrimeElevenOneCoreRows
import Erdos1052Z11FarPrimeElevenTwoCoreRows
import Erdos1052Z11FarPrimeElevenTwoParentRows
import Erdos1052Z11FarOneParentShortBlock
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarPrimeElevenSuccessorExclusions

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarTwoParentRowCheck (farTwoParentFirstCandidates)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck
  (farPrimeElevenSuccessorCheck far_prime_eleven_successor_check_sound farPrimeElevenCoreOnlyRow
    farPrimeElevenOneParentRow farPrimeElevenTwoParentRow)
open OMA.Erdos1052Z11FarPrimeElevenCoreOnlyRows (far_prime_eleven_core_only_rows)
open OMA.Erdos1052Z11FarPrimeElevenNoCoreRows (far_prime_eleven_rows_no_core)
open OMA.Erdos1052Z11FarPrimeElevenOneCoreRows (far_prime_eleven_rows_one_core)
open OMA.Erdos1052Z11FarPrimeElevenTwoCoreRows (far_prime_eleven_rows_two_core)
open OMA.Erdos1052Z11FarPrimeElevenTwoParentRows (far_prime_eleven_rows_two_parent)
open private free from Erdos1052Z11Core45FarSieveData
open OMA.Erdos1052Z11FarLastSmallSeedRowCoverage
  (far_core_only_seed_check far_one_parent_seed_check far_two_parent_seed_check)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10500000

/-- A successor using only core factors cannot supply the eleven seed. -/
theorem far_prime_eleven_core_only_avoids {b q t j : ℕ} {R : Finset ℕ}
    (hb : b ∈ partners) (hq : q.Prime) (hqLo : 58922351164924629223 ≤ q) (hqHi : q ≤ 10 ^ 45)
    (ht : t ∈ nearElevenWidePrimeRange 191 245627) (hj : j ≤ 42) (hjEven : j % 2 = 0)
    (hR : R ⊆ free b) (hShape : q + 1 = 2 * 11 ^ j * ∏ d ∈ R, d) : ¬ q ∣ 1 + 11 ^ (2 * t) := by
  exact far_prime_eleven_successor_check_sound hq hqLo hqHi ht
    (far_core_only_seed_check (check := farPrimeElevenSuccessorCheck)
      (far_prime_eleven_core_only_rows hb hj hjEven) hb hqHi hR hShape)

/-- A successor with exactly one earlier exterior cannot supply the eleven seed. -/
theorem far_prime_eleven_one_parent_avoids {b q t j a : ℕ} {R : Finset ℕ}
    (hb : b ∈ partners) (hq : q.Prime) (hqLo : 58922351164924629223 ≤ q) (hqHi : q ≤ 10 ^ 45)
    (ht : t ∈ nearElevenWidePrimeRange 191 245627) (hjEven : j % 2 = 0)
    (ha : a ∈ farTenthPrimeCandidates) (haLo : 58922351164924629223 ≤ a)
    (hR : R ⊆ free b) (hCard : R.card ≤ 2) (hj : j ≤ 22)
    (hjOne : 0 < R.card → j ≤ 14) (hjTwo : R.card = 2 → j ≤ 6)
    (hShape : q + 1 = 2 * 11 ^ j * a * ∏ d ∈ R, d) : ¬ q ∣ 1 + 11 ^ (2 * t) := by
  exact far_prime_eleven_successor_check_sound hq hqLo hqHi ht
    (far_one_parent_seed_check (check := farPrimeElevenSuccessorCheck)
      (fun hj => far_prime_eleven_rows_no_core hj hjEven)
      (fun hj => far_prime_eleven_rows_one_core hj hjEven)
      (fun hj => far_prime_eleven_rows_two_core hj hjEven)
      hb hqHi ha haLo hR hCard hj hjOne hjTwo hShape)

/-- A successor with two earlier exteriors cannot supply the eleven seed. -/
theorem far_prime_eleven_two_parents_avoids {q t j a b : ℕ}
    (hq : q.Prime) (hqLo : 58922351164924629223 ≤ q) (hqHi : q ≤ 10 ^ 45)
    (ht : t ∈ nearElevenWidePrimeRange 191 245627) (hj : j ≤ 4) (hjEven : j % 2 = 0)
    (ha : a ∈ farNinePrimeList) (hb : b ∈ farTenthPrimeCandidates) (hAB : a < b)
    (hShape : q + 1 = 2 * 11 ^ j * a * b) : ¬ q ∣ 1 + 11 ^ (2 * t) := by
  exact far_prime_eleven_successor_check_sound hq hqLo hqHi ht
    (far_two_parent_seed_check (check := farPrimeElevenSuccessorCheck)
      (far_prime_eleven_rows_two_parent hj hjEven) hqHi ha hb hAB hShape)

#print axioms far_prime_eleven_core_only_avoids
#print axioms far_prime_eleven_one_parent_avoids
#print axioms far_prime_eleven_two_parents_avoids

end OMA.Erdos1052Z11FarPrimeElevenSuccessorExclusions
