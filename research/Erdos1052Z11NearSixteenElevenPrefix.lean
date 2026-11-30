import Erdos1052Z11NearSixteenTenSmallExteriors
import Erdos1052Z11NearFourBlocksElevenPrefix
import Erdos1052Z11NearSixteenRelativeSeedBound
import Erdos1052Z11SixteenExteriorPrimes
import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenElevenPrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenTenSmallExteriors (near_sixteen_ten_small_exteriors)
open OMA.Erdos1052Z11NearFourBlocksElevenPrefix (core45_near_eleven_small_of_five_large)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11SixteenExteriorPrimes (core45_requires_sixteen_exteriors)
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

/-- With a close prime and at most sixteen exterior primes, eleven exterior
primes satisfy uniform bounds on size, successor valuation and product. -/
theorem core45_near_sixteen_eleven_prefix {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 10 ^ 72) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1083 ∧ (∏ p ∈ U, p) ≤ 10 ^ 337 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 16 → _
  intro hCount
  have he838 := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  have he382 : 382 ≤ n.factorization 11 := by omega
  obtain ⟨U, hU, hCard, hSmall, hVal, hProd⟩ :=
    near_sixteen_ten_small_exteriors h hS hm4 he4 hb hCore hc hcD he382 hCount
  change U ⊆ T at hU
  by_cases hExtend : ∃ p ∈ T \ U, p < 10 ^ 71
  · obtain ⟨p, hp, hpBound⟩ := hExtend
    obtain ⟨hpT, hpOutside⟩ := Finset.mem_sdiff.mp hp
    refine ⟨insert p U, Finset.insert_subset hpT hU, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpOutside, hCard]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqU
      · exact hpBound.trans_le (by decide)
      · exact (hSmall q hqU).trans_le (by decide)
    · rw [Finset.sum_insert hpOutside]
      have hpVal := binary_weight_le_of_bound (k := 236) hpBound (by decide)
      omega
    · rw [Finset.prod_insert hpOutside]
      calc
        _ ≤ 10 ^ 71 * 10 ^ 266 := Nat.mul_le_mul hpBound.le hProd
        _ = 10 ^ 337 := by rw [← pow_add]
  · have hCountLo : 16 ≤ T.card := core45_requires_sixteen_exteriors h hS hm4 he4 hb hCore
    have hEnough : 5 ≤ (T \ U).card := by
      have hCardOut := Finset.card_sdiff_add_card_eq_card hU
      omega
    obtain ⟨H, hH, hHCard⟩ := Finset.exists_subset_card_eq hEnough
    refine core45_near_eleven_small_of_five_large h hS hm4 he4 hb hCore hc hcD he382
      hCount (hH.trans Finset.sdiff_subset) hHCard ?_
    intro p hp
    have hpBig : 10 ^ 71 ≤ p := le_of_not_gt (fun hpLt => hExtend ⟨p, hH hp, hpLt⟩)
    exact (by decide : (10 : ℕ) ^ 64 ≤ 10 ^ 71).trans hpBig

#print axioms core45_near_sixteen_eleven_prefix

end OMA.Erdos1052Z11NearSixteenElevenPrefix
