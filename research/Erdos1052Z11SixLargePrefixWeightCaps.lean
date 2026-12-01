import Erdos1052Z11DivisorsAfterSmallestPairsCore41
import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearExactTenSeedFifthTable
import Erdos1052Z11NearPrefixWeightCatalog
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Dedup
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargePrefixWeightCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)
open private sum_weights_le_of_excess from Erdos1052Z11NearPrefixWeightCatalog

set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

private theorem sum_weights_le_of_catalog_excess {U : Finset ℕ} {xs : List ℕ} {base extra : ℕ}
    (hMem : ∀ p ∈ U, p ∈ xs)
    (hExtra : (xs.map fun p => padicValNat 2 (p + 1) - base).sum ≤ extra) :
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ U.card * base + extra := by
  have hSub : U ⊆ xs.dedup.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr (hMem p hp))
  have hSum :
      (xs.dedup.map fun p => padicValNat 2 (p + 1) - base).sum ≤
        (xs.map fun p => padicValNat 2 (p + 1) - base).sum :=
    ((List.dedup_sublist xs).map (fun p => padicValNat 2 (p + 1) - base)).sum_le_sum
      (fun a _ => Nat.zero_le a)
  exact sum_weights_le_of_excess hSub (List.nodup_dedup xs) (hSum.trans hExtra)

private theorem far_catalog_excess :
    (farNinePrimeList.map fun p => padicValNat 2 (p + 1) - 54).sum = 134 := by
  decide +kernel

private theorem near_catalog_excess {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ((c :: beforeSixthList b c).map fun p => padicValNat 2 (p + 1) - 49).sum =
      (if c = 25364273089539473407 then 108 else 96) := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

/-- Nine primes from the distant prefix catalog contribute at most 620. -/
theorem far_six_large_prefix_binary_weight_le {U : Finset ℕ} (hCard : U.card ≤ 9)
    (hMem : ∀ p ∈ U, p ∈ farNinePrimeList) :
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 620 := by
  have hBound := sum_weights_le_of_catalog_excess (base := 54) (extra := 134)
    hMem far_catalog_excess.le
  exact hBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 54 hCard) 134)

/-- The close prime and up to five other small primes contribute at most 402. -/
theorem near_six_large_prefix_binary_weight_le {b c : ℕ} {U : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hCard : U.card ≤ 6)
    (hMem : ∀ p ∈ U, p = c ∨ p ∈ beforeSixthList b c) :
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 402 := by
  have hExtra : ((c :: beforeSixthList b c).map fun p => padicValNat 2 (p + 1) - 49).sum ≤ 108 := by
    rw [near_catalog_excess hb hc]
    split <;> decide
  have hBound := sum_weights_le_of_catalog_excess (base := 49) (extra := 108)
    (fun p hp => List.mem_cons.mpr (hMem p hp)) hExtra
  exact hBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 49 hCard) 108)

#print axioms far_six_large_prefix_binary_weight_le
#print axioms near_six_large_prefix_binary_weight_le

end OMA.Erdos1052Z11SixLargePrefixWeightCaps
