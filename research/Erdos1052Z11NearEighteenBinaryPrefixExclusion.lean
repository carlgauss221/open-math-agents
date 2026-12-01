import Erdos1052Z11NearEighteenBinaryPrefixCheck1
import Erdos1052Z11NearEighteenBinaryPrefixCheck2
import Erdos1052Z11NearEighteenBinaryPrefixCheck3
import Erdos1052Z11NearEighteenBinaryPrefixCheck4
import Erdos1052Z11NearEighteenBinaryPrefixCheck5
import Erdos1052Z11NearEighteenBinaryPrefixCheck6
import Erdos1052Z11NearEighteenBinaryPrefixCheck7
import Erdos1052Z11NearEighteenBinaryPrefixCheck8

namespace OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6 nearNinePrimeTreePart7
  nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 26000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 110000

private theorem close_checked : ∀ p ∈ closePrimes, prefixOrderCheck p = true := by
  decide +kernel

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


/-- The close prime and each of the first nine subsequent minima avoid
the binary seed at every surviving half-index in the enlarged window. -/
theorem near_eighteen_prefix_prime_not_dvd_binary {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ nearEighteenBinaryHalfIndices) (hpPrime : p.Prime) (hsPrime : s.Prime)
    (hsOdd : Odd s) : ¬ p ∣ 2 ^ (2 * s) + 1 :=
  not_dvd_binary_of_prefix_order_check
    (hCat.elim (close_checked p) (List.all_eq_true.mp near_checked p)) hs hpPrime hsPrime hsOdd

#print axioms near_eighteen_prefix_prime_not_dvd_binary

end OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion
