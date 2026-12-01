import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FarSevenLargeBinaryBound
import Erdos1052Z11TwoLargeBinarySophieCofactors
import Erdos1052Z11AtMostTwoLargeElevenSeedPrimes
import Erdos1052Z11FarBinarySuccessorResidues52109
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeBinarySuccessor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11FarSevenLargeBinaryBound (core45_far_m_lt_104218_at_seven_large)
open OMA.Erdos1052Z11TwoLargeBinarySophieCofactors (core45_single_sophie_cofactors)
open OMA.Erdos1052Z11AtMostTwoLargeElevenSeedPrimes
  (core45_sophie_correction_bound_of_no_large_nonseed_divisor)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private raw_sophie_blocks_ge dvd_of_sophie_correction_cut from Erdos1052Z11AtLeastTwoLargeNonseeds
open private raw_sophie_shift_not_dvd_52109 from Erdos1052Z11FarBinarySuccessorResidues52109

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 3000

/-- With three large binary seed divisors in the far profile, the large divisor
of a singleton Sophie factor has a successor divisor outside both seeds. -/
theorem core45_far_three_large_binary_has_nonseed_successor_divisor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T G m e X N B hCount hm hB
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Q := T.filter (fun p => p ∣ X)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let s := m / 2
  change m % 4 = 2 at hm4
  have hSmall : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hSmall442 : (∏ p ∈ S, p) ≤ 10 ^ 442 :=
    hSmall.trans (Nat.pow_le_pow_right (by decide) (by decide))
  obtain ⟨p, hp, d, hdPos, hdCap, hdSign⟩ :=
    (core45_single_sophie_cofactors h hS hm4 he4 hb hCore hSmall442).2 hB
  refine ⟨p, hp, ?_⟩
  by_contra hNone
  have hNo (q : ℕ) (hq : q ∈ N) : ¬ q ∣ p + 1 := fun hDiv => hNone ⟨q, hq, hDiv⟩
  have hKProd : (∏ q ∈ K, q) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hSQK : S ∩ Q ⊆ K := by
    intro q hq
    obtain ⟨hqS, hqQ⟩ := Finset.mem_inter.mp hq
    have hqX := (Finset.mem_filter.mp hqQ).2
    exact Finset.mem_filter.mpr
      ⟨hqS, Or.inl (hqX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))⟩
  have hPrimeT (q : ℕ) (hq : q ∈ T) : q.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hq).1))
  have hProduct : (∏ q ∈ S ∩ Q, q) ≤ 10 ^ 68 := by
    refine (Finset.prod_le_prod_of_subset_of_one_le' hSQK ?_).trans hKProd
    intro q hq _
    exact (hPrimeT q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos
  have hdHi : d ≤ 5 * 10 ^ 68 := hdCap.trans (Nat.mul_le_mul_left 5 hProduct)
  have hmHi : m < 104218 :=
    core45_far_m_lt_104218_at_seven_large h hS hm4 he4 hb hCore hAbsent hCount
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsHi : s < 52109 := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  obtain ⟨hMinus, hPlus⟩ := raw_sophie_blocks_ge (by omega : 3 ≤ s)
  have hScale : 10 * 11 ^ 69 * 10 ^ 555 < (2 : ℕ) ^ (s - 1) :=
    (by decide +kernel : 10 * 11 ^ 69 * 10 ^ 555 < (2 : ℕ) ^ 2502).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hObstruct {F : ℕ} (hSign : F = sophieMinus s ∨ F = sophiePlus s)
      (hFact : F = p * d) : False := by
    have hLower : (2 : ℕ) ^ (s - 1) ≤ F := by
      rcases hSign with rfl | rfl <;> assumption
    have hCorrection := core45_sophie_correction_bound_of_no_large_nonseed_divisor
      h hS hm4 he4 hb hCore hCount hp hNo hFact hdCap
    have hDvd : (11 : ℕ) ^ 70 ∣ F + d :=
      dvd_of_sophie_correction_cut (hScale.trans_le hLower) hCorrection
    exact raw_sophie_shift_not_dvd_52109 hsOdd hsLo hsHi hSign hdPos hdHi hDvd
  exact hdSign.elim (hObstruct (Or.inl rfl)) (hObstruct (Or.inr rfl))

#print axioms core45_far_three_large_binary_has_nonseed_successor_divisor

end OMA.Erdos1052Z11FarThreeBinarySuccessor
