import Erdos1052Z11FarSevenLargeBinaryBound
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11PrimeElevenSeedOrder
import Erdos1052Z11HigherBinaryHalfIndices
import Erdos1052Z11FarEighteenNinePrefix
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11FarNinePrimeSeedExclusions
import Erdos1052Z11FarCompositeElevenPrefixExclusion
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSmallSeedSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarSevenLargeBinaryBound (core45_far_m_lt_104218_at_seven_large)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eighteen_eleven_exponent_lt_118488)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11FarEighteenNinePrefix (core45_far_nine_in_catalog_at_eighteen)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_far_eighteen_eleven_half_cases)
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_binary_not_dvd far_nine_prime_eleven_not_dvd)
open OMA.Erdos1052Z11FarCompositeElevenPrefixExclusion (far_nine_eleven_composite_seed_exclusion)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- Nine small exteriors divide neither seed. The other two account for any
small seed divisors and give a product bound of `10^68`. -/
theorem core45_far_small_seed_support_le_two {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → K.card ≤ 2 ∧ (∏ p ∈ K, p) ≤ 10 ^ 68 ∧
      ∃ U ⊆ S, U.card = 9 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e := by
  intro P T S m e K hCount
  obtain ⟨_, _, hSCard, hSSize, _⟩ :=
    core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount
  change S.card = 11 at hSCard
  change (∀ p ∈ S, p ≤ 10 ^ 34) at hSSize
  have hmHi : m < 104218 := core45_far_m_lt_104218_at_seven_large h hS hm4 he4 hb hCore hAbsent hCount
  have heHi : e < 118488 :=
    core45_far_eighteen_eleven_exponent_lt_118488 h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨hmLo, hmCases⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  change 5006 ≤ m at hmLo
  change (m / 2).Prime ∨ 12530018 ≤ m at hmCases
  have hTCases := core45_far_eighteen_eleven_half_cases h hS hm4 he4 hb hCore hAbsent hCount
  let s := m / 2
  let t := e / 2
  have hsPrime : s.Prime := hmCases.resolve_right (by omega)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change 191 ≤ t ∧ (t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2) at hTCases
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have heEq : e = 2 * t := by dsimp only [t]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have htOdd : Odd t := Nat.odd_iff.mpr (by dsimp only [t]; omega)
  have hsLo : 2503 ≤ s := by omega
  have hsHi : s < 52109 := by omega
  have htHi : t < 59244 := by omega
  obtain ⟨U, hU, hUCard, hUList⟩ :=
    core45_far_nine_in_catalog_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have hUS : U ⊆ S := by
    intro p hp
    obtain ⟨hpT, hpLo⟩ := Finset.mem_filter.mp (hU hp)
    exact Finset.mem_filter.mpr ⟨hpT, hpLo.trans (by decide)⟩
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hNoSeed (p : ℕ) (hp : p ∈ U) : ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e := by
    have hpCat := hUList p hp
    have hpFloor := far_nine_prime_list_floor hpCat
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hUS hp)).1).1
    have hpPrime := (hP p hpP).1
    constructor
    · intro hpDvd
      rw [hmEq] at hpDvd
      have hpOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime
        ((by decide : 5 < 58922351164924629223).trans_le hpFloor) hsPrime hsOdd hpDvd
      exact far_nine_binary_not_dvd p hpCat s hsPrime hsLo hsHi hpOrder hpDvd
    · intro hpDvd
      rw [heEq] at hpDvd
      rcases hTCases.2 with htPrime | htComposite
      · have hpOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime
          ((by decide : 61 < 58922351164924629223).trans_le hpFloor) htPrime htOdd hpDvd
        exact far_nine_prime_eleven_not_dvd p hpCat t htPrime hTCases.1 htHi hpOrder
          (by simpa only [Nat.add_comm] using hpDvd)
      · exact far_nine_eleven_composite_seed_exclusion hpCat htComposite hpDvd
  have hKSub : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hNoSeed p hpU).1 (hNoSeed p hpU).2⟩
  have hDiff : (S \ U).card = 2 := by rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hKCard : K.card ≤ 2 := (Finset.card_le_card hKSub).trans_eq hDiff
  have hKProd : (∏ p ∈ K, p) ≤ 10 ^ 68 := calc
    _ ≤ ∏ _p ∈ K, (10 : ℕ) ^ 34 :=
      Finset.prod_le_prod' fun p hp => hSSize p (Finset.mem_sdiff.mp (hKSub hp)).1
    _ = (10 ^ 34) ^ K.card := by rw [Finset.prod_const]
    _ ≤ (10 ^ 34) ^ 2 := Nat.pow_le_pow_right (by decide) hKCard
    _ = 10 ^ 68 := by rw [← pow_mul]
  exact ⟨hKCard, hKProd, U, hUS, hUCard, hNoSeed⟩

#print axioms core45_far_small_seed_support_le_two

end OMA.Erdos1052Z11FarSmallSeedSupport
