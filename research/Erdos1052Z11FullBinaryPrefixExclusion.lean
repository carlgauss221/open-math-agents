import Erdos1052Z11FullBinaryPrefixLowerIndexFacts
import Erdos1052Z11FullBinaryPrefixUpperIndexFacts
import Erdos1052Z11SixLargeBinaryHalfIndexSieve
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11Core45SeedSmallOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FullBinaryPrefixExclusion

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve (binarySurvivors14203)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6 nearNinePrimeTreePart7
  nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000

private def orderRowCheck (row : ℕ × List ℕ) : Bool :=
  decide (row.2.prod = Nat.gcd (row.1 - 1) binarySeedIndexProduct) &&
    row.2.all (fun s =>
      decide (1382 ≤ s ∧ s < 20538 ∧ fastPrimeCheck s = true ∧
        (2 ^ (2 * s) + 1) % row.1 ≠ 0))

private theorem order_rows_checked : binaryPrefixOrderRows.all orderRowCheck = true := by
  decide +kernel

private def prefixOrderCheck (p : ℕ) : Bool :=
  decide (61 < p) &&
    if (p - 1) % 4 = 0 then
      decide (Nat.gcd (p - 1) binarySeedIndexProduct = 1) ||
        binaryPrefixOrderRows.any (fun row => decide (p = row.1))
    else true

private def prefixTreeCheck (tree : CoreTree) : Bool :=
  tree.toList.all prefixOrderCheck

private theorem branch_check_of_checks {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixTreeCheck left = true) (hRight : prefixTreeCheck right = true) :
    prefixTreeCheck (.branch size pivot left right) = true := by
  change (left.toList ++ right.toList).all prefixOrderCheck = true
  rw [List.all_append, show left.toList.all prefixOrderCheck = true from hLeft,
    show right.toList.all prefixOrderCheck = true from hRight]
  rfl

private theorem binary_seed_index_data_of_mem {s : ℕ} (hs : s ∈ binarySurvivors14203) :
    s.Prime ∧ Odd s ∧ s ∣ binarySeedIndexProduct := by
  have hData : 1382 ≤ s ∧ s < 20538 ∧ s % 2 = 1 ∧ fastPrimeCheck s = true ∧
      s ∣ binarySeedIndexProduct := by
    rcases Finset.mem_union.mp hs with hOld | hNew
    · exact lower_index_data s hOld
    · exact upper_index_data s (List.mem_toFinset.mp hNew)
  obtain ⟨hLo, hHi, hOdd, hCheck, hDvd⟩ := hData
  exact ⟨(fast_prime_check_iff hLo hHi).mp hCheck, Nat.odd_iff.mpr hOdd, hDvd⟩

private theorem not_dvd_binary_of_prefix_order_check {p s : ℕ}
    (hCell : prefixOrderCheck p = true) (hs : s ∈ binarySurvivors14203) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hFloor, hChecks⟩ := Bool.and_eq_true_iff.mp hCell
  have hpLo : 61 < p := of_decide_eq_true hFloor
  obtain ⟨hsPrime, hsOdd, hProd⟩ := binary_seed_index_data_of_mem hs
  have hm4 : (2 * s) % 4 = 2 := by
    have := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime (by omega) hsPrime hsOdd hRaw
  have hFour : 4 ∣ p - 1 := (dvd_mul_right 4 s).trans hOrder
  rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp hFour)] at hChecks
  have hGcdDvd := Nat.dvd_gcd ((dvd_mul_left s 4).trans hOrder) hProd
  rcases Bool.or_eq_true_iff.mp hChecks with hCoprime | hExceptional
  · have hGcdEq : Nat.gcd (p - 1) binarySeedIndexProduct = 1 := of_decide_eq_true hCoprime
    exact hsPrime.not_dvd_one (hGcdEq ▸ hGcdDvd)
  · obtain ⟨row, hRowMem, hRowAt⟩ := List.any_eq_true.mp hExceptional
    have hP : p = row.1 := of_decide_eq_true hRowAt
    obtain ⟨hFactor, hResidue⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp order_rows_checked row hRowMem)
    have hFactorEq : row.2.prod = Nat.gcd (row.1 - 1) binarySeedIndexProduct :=
      of_decide_eq_true hFactor
    have hDiv : s ∣ row.2.prod := by
      rw [hFactorEq, ← hP]
      exact hGcdDvd
    obtain ⟨t, ht, hsDvd⟩ := (Prime.dvd_prod_iff hsPrime.prime).mp hDiv
    have hTest : 1382 ≤ t ∧ t < 20538 ∧ fastPrimeCheck t = true ∧ (2 ^ (2 * t) + 1) % row.1 ≠ 0 :=
      of_decide_eq_true (List.all_eq_true.mp hResidue t ht)
    obtain ⟨htLo, htHi, htCheck, hNonzero⟩ := hTest
    have htPrime := (fast_prime_check_iff htLo htHi).mp htCheck
    have hIndex : s = t := ((Nat.dvd_prime htPrime).mp hsDvd).resolve_left hsPrime.ne_one
    have hZero := Nat.dvd_iff_mod_eq_zero.mp hRaw
    rw [hIndex, hP] at hZero
    exact hNonzero hZero

private theorem far_checked : prefixTreeCheck farNinePrimeTree = true := by decide +kernel

private theorem close_checked : ∀ p ∈ closePrimes, prefixOrderCheck p = true := by decide +kernel

private theorem near_part_1_checked : prefixTreeCheck nearNinePrimeTreePart1 = true := by decide +kernel
private theorem near_part_2_checked : prefixTreeCheck nearNinePrimeTreePart2 = true := by decide +kernel
private theorem near_part_3_checked : prefixTreeCheck nearNinePrimeTreePart3 = true := by decide +kernel
private theorem near_part_4_checked : prefixTreeCheck nearNinePrimeTreePart4 = true := by decide +kernel
private theorem near_part_5_checked : prefixTreeCheck nearNinePrimeTreePart5 = true := by decide +kernel
private theorem near_part_6_checked : prefixTreeCheck nearNinePrimeTreePart6 = true := by decide +kernel
private theorem near_part_7_checked : prefixTreeCheck nearNinePrimeTreePart7 = true := by decide +kernel
private theorem near_part_8_checked : prefixTreeCheck nearNinePrimeTreePart8 = true := by decide +kernel

private theorem near_checked : prefixTreeCheck nearNinePrimeTree = true :=
  branch_check_of_checks (size := 7150) (pivot := 52976280099104918601852716301048997)
    (branch_check_of_checks (size := 3575) (pivot := 155584290694644343131942246416383)
      (branch_check_of_checks (size := 1787) (pivot := 555744822012244173745307767807)
        near_part_1_checked near_part_2_checked)
      (branch_check_of_checks (size := 1788) (pivot := 3919552781254213051187031355534927)
        near_part_3_checked near_part_4_checked))
    (branch_check_of_checks (size := 3575) (pivot := 2759365161742270170970266233944408063)
      (branch_check_of_checks (size := 1787) (pivot := 439898402831351004766838391299663251)
        near_part_5_checked near_part_6_checked)
      (branch_check_of_checks (size := 1788) (pivot := 12820296468332833691689467445196020543)
        near_part_7_checked near_part_8_checked))

/-- The ranked far prefix avoids every normalized binary seed in the full catalogue. -/
theorem far_prefix_prime_not_dvd_binary_at_most_six_large {p s : ℕ}
    (hCat : p ∈ farNinePrimeList) (hs : s ∈ binarySurvivors14203) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 :=
  not_dvd_binary_of_prefix_order_check (List.all_eq_true.mp far_checked p hCat) hs hpPrime

/-- The close primes and the ranked near prefix avoid the same binary seeds. -/
theorem near_prefix_prime_not_dvd_binary_at_most_six_large {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ binarySurvivors14203) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 :=
  not_dvd_binary_of_prefix_order_check
    (hCat.elim (close_checked p) (List.all_eq_true.mp near_checked p)) hs hpPrime

#print axioms far_prefix_prime_not_dvd_binary_at_most_six_large
#print axioms near_prefix_prime_not_dvd_binary_at_most_six_large

end OMA.Erdos1052Z11FullBinaryPrefixExclusion
