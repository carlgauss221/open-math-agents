import Erdos1052Z11ElevenSeedShapeCoprimality
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearNineCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedPrefixCoprimality

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6 nearNinePrimeTreePart7
  nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData
open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358 (elevenHalvesThrough20358)
open OMA.Erdos1052Z11ElevenSeedShapesThrough10179
  (elevenSeedProductThrough normalized_eleven_seed_dvd_product)
open private dvd_nat_list_prod_of_mem from Erdos1052Z11ElevenSeedShapeCoprimality

set_option maxRecDepth 44000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 25000

private theorem far_product_coprime :
    farNinePrimeList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private def closePrimeList : List ℕ := [25364273089539473407, 40509232342592651263]

private theorem close_product_coprime :
    closePrimeList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem near_part_1_coprime :
    nearNinePrimeTreePart1.toList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem near_part_2_coprime :
    nearNinePrimeTreePart2.toList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem near_part_3_coprime :
    nearNinePrimeTreePart3.toList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem near_part_4_coprime :
    nearNinePrimeTreePart4.toList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem near_part_5_coprime :
    nearNinePrimeTreePart5.toList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem near_part_6_coprime :
    nearNinePrimeTreePart6.toList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem near_part_7_coprime :
    nearNinePrimeTreePart7.toList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem near_part_8_coprime :
    nearNinePrimeTreePart8.toList.prod.Coprime (elevenSeedProductThrough 10179) := by decide +kernel

private theorem prefix_branch_coprime {size pivot : ℕ} {left right : CoreTree}
    (hl : left.toList.prod.Coprime (elevenSeedProductThrough 10179))
    (hr : right.toList.prod.Coprime (elevenSeedProductThrough 10179)) :
    (CoreTree.branch size pivot left right).toList.prod.Coprime (elevenSeedProductThrough 10179) := by
  change (left.toList ++ right.toList).prod.Coprime (elevenSeedProductThrough 10179)
  rw [List.prod_append]
  exact hl.mul_left hr

private theorem near_product_coprime :
    nearNinePrimeList.prod.Coprime (elevenSeedProductThrough 10179) :=
  prefix_branch_coprime (size := 7150) (pivot := 52976280099104918601852716301048997)
    (prefix_branch_coprime (size := 3575) (pivot := 155584290694644343131942246416383)
      (prefix_branch_coprime (size := 1787) (pivot := 555744822012244173745307767807)
        near_part_1_coprime near_part_2_coprime)
      (prefix_branch_coprime (size := 1788) (pivot := 3919552781254213051187031355534927)
        near_part_3_coprime near_part_4_coprime))
    (prefix_branch_coprime (size := 3575) (pivot := 2759365161742270170970266233944408063)
      (prefix_branch_coprime (size := 1787) (pivot := 439898402831351004766838391299663251)
        near_part_5_coprime near_part_6_coprime)
      (prefix_branch_coprime (size := 1788) (pivot := 12820296468332833691689467445196020543)
        near_part_7_coprime near_part_8_coprime))

private theorem not_dvd_of_prefix_coprime {ps : List ℕ} {p t : ℕ}
    (hc : ps.prod.Coprime (elevenSeedProductThrough 10179))
    (hp : p ∈ ps) (hPrime : p.Prime) (ht : t ∈ elevenHalvesThrough20358)
    (he : 2 * t ≤ 10179) : ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 := by
  intro hDvd
  exact hPrime.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd
    (dvd_nat_list_prod_of_mem hp) (hDvd.trans (normalized_eleven_seed_dvd_product ht he)))

/-- The far prefix avoids the normalized eleven seeds in the bounded window. -/
theorem far_prefix_prime_not_dvd_eleven_through_10179 {p t : ℕ}
    (hp : p ∈ farNinePrimeList) (hPrime : p.Prime)
    (ht : t ∈ elevenHalvesThrough20358) (he : 2 * t ≤ 10179) :
    ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 :=
  not_dvd_of_prefix_coprime far_product_coprime hp hPrime ht he

/-- The close prime and near prefix avoid the same normalized eleven seeds. -/
theorem near_prefix_prime_not_dvd_eleven_through_10179 {p t : ℕ}
    (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (hPrime : p.Prime)
    (ht : t ∈ elevenHalvesThrough20358) (he : 2 * t ≤ 10179) :
    ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 := by
  rcases hp with hClose | hNear
  · have hpList : p ∈ closePrimeList := by
      simpa only [closePrimes, closePrimeList, Finset.mem_insert, Finset.mem_singleton,
        List.mem_cons, List.not_mem_nil, or_false] using hClose
    exact not_dvd_of_prefix_coprime close_product_coprime hpList hPrime ht he
  · exact not_dvd_of_prefix_coprime near_product_coprime hNear hPrime ht he

#print axioms far_prefix_prime_not_dvd_eleven_through_10179
#print axioms near_prefix_prime_not_dvd_eleven_through_10179

end OMA.Erdos1052Z11ElevenSeedPrefixCoprimality
