import Erdos1052Z11SevenLargeExponentBoundsAtTwenty
import Erdos1052Z11FarNineOrdersThrough69679
import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11FarCompositeElevenPrefixExclusion
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11PrimeElevenSeedOrder
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11SevenLargeExponentBoundsAtTwenty (core45_seven_large_at_twenty_exponent_bounds)
open OMA.Erdos1052Z11FarNineOrdersThrough69679 (far_nine_prime_order_half_le_34511)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight_le_528)
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_binary_not_dvd far_nine_prime_eleven_not_dvd)
open OMA.Erdos1052Z11FarCompositeElevenPrefixExclusion (far_nine_eleven_composite_seed_exclusion)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

/-- In the far profile nine small primes miss both seeds. At most four
small exteriors can divide the seeds, and each uses binary weight one. -/
theorem core45_far_seven_large_small_seed_support_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → K.card ≤ 4 ∧ (∏ p ∈ K, p) ≤ 10 ^ 180 ∧
      (∑ p ∈ S, padicValNat 2 (p + 1)) + 148 * K.card ≤ 1124 ∧
      ∃ U ⊆ S, U.card = 9 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 528 ∧
        ∀ p ∈ U, ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e := by
  intro P T S G m e K hCount hG
  let s := m / 2
  let t := e / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, hSCard, _, _, _, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  obtain ⟨_, _, hsPrime, htCases, hFar⟩ :=
    core45_seven_large_at_twenty_exponent_bounds h hS hm4 he4 hb hCore hCount hG
  obtain ⟨hmHi, heHi⟩ := hFar hAbsent
  change S.card = 13 at hSCard
  change m ≤ 129230 at hmHi
  change e ≤ 137970 at heHi
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2 at htCases
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have heEq : e = 2 * t := by dsimp only [t]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have htOdd : Odd t := Nat.odd_iff.mpr (by dsimp only [t]; omega)
  have hsLo : 2503 ≤ s := by
    have hmLo : 5006 ≤ m :=
      (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
    omega
  have htLo : 191 ≤ t := by
    have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at heCases
    omega
  have hsHi : s ≤ 69679 := by omega
  have htHi : t ≤ 69679 := by omega
  obtain ⟨U, hUS, hUCard, hUWeight, hUCat⟩ :=
    core45_far_nine_small_prefix_weight_le_528 h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  change (∑ p ∈ U, w p) ≤ 528 at hUWeight
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPP (p : ℕ) (hp : p ∈ S) : p ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  have hAvoid (p : ℕ) (hp : p ∈ U) : ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e := by
    have hpCat := hUCat p hp
    have hpFloor := far_nine_prime_list_floor hpCat
    have hpPrime := (hP p (hPP p (hUS hp))).1
    constructor
    · intro hpDvd
      rw [hmEq] at hpDvd
      have hpOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime
        ((by decide : 5 < 58922351164924629223).trans_le hpFloor) hsPrime hsOdd hpDvd
      have hsShort := far_nine_prime_order_half_le_34511 hpCat hsPrime (by omega) hsHi hpOrder
      exact far_nine_binary_not_dvd p hpCat s hsPrime hsLo (by omega) hpOrder hpDvd
    · intro hpDvd
      rw [heEq] at hpDvd
      rcases htCases with htPrime | htComposite
      · have hpOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime
          ((by decide : 61 < 58922351164924629223).trans_le hpFloor) htPrime htOdd hpDvd
        have htShort := far_nine_prime_order_half_le_34511 hpCat htPrime (by omega) htHi hpOrder
        exact far_nine_prime_eleven_not_dvd p hpCat t htPrime htLo (by omega) hpOrder
          (by simpa only [Nat.add_comm] using hpDvd)
      · exact far_nine_eleven_composite_seed_exclusion hpCat htComposite hpDvd
  have hKSub : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hAvoid p hpU).1 (hAvoid p hpU).2⟩
  have hDiff : (S \ U).card = 4 := by rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hKCard : K.card ≤ 4 := (Finset.card_le_card hKSub).trans_eq hDiff
  have hSmall (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hp).2
  have hKProd : (∏ p ∈ K, p) ≤ 10 ^ 180 := calc
    _ ≤ ∏ _p ∈ K, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun p hp =>
      hSmall p (Finset.mem_sdiff.mp (hKSub hp)).1
    _ = (10 ^ 45) ^ K.card := Finset.prod_const _
    _ ≤ (10 ^ 45) ^ 4 := Nat.pow_le_pow_right (by decide) hKCard
    _ = 10 ^ 180 := (pow_mul 10 45 4).symm
  have hSeedWeight (p : ℕ) (hp : p ∈ K) : w p = 1 := by
    obtain ⟨hpS, hpKind⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hPP p hpS)
    rcases hpKind with hpBinary | hpEleven
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBinary
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpEleven)
  have hKWeight : (∑ p ∈ K, w p) = K.card := by
    rw [Finset.sum_congr rfl hSeedWeight]
    simp
  have hRestCard : ((S \ U) \ K).card = 4 - K.card := by
    rw [Finset.card_sdiff_of_subset hKSub, hDiff]
  have hRestWeight : (∑ p ∈ (S \ U) \ K, w p) ≤ 149 * (4 - K.card) := calc
    _ ≤ ∑ _p ∈ (S \ U) \ K, (149 : ℕ) := Finset.sum_le_sum fun p hp =>
      binary_weight_le_of_bound (Nat.lt_succ_of_le
        (hSmall p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1))
        (by decide +kernel : 10 ^ 45 + 1 < 2 ^ (149 + 1))
    _ = 149 * (4 - K.card) := by simp [hRestCard, Nat.mul_comm]
  have hBudget : (∑ p ∈ S, w p) + 148 * K.card ≤ 1124 := by
    rw [← Finset.sum_sdiff hUS, ← Finset.sum_sdiff hKSub, hKWeight]
    omega
  exact ⟨hKCard, hKProd, hBudget, U, hUS, hUCard, hUWeight, hAvoid⟩

#print axioms core45_far_seven_large_small_seed_support_at_twenty

end OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty
