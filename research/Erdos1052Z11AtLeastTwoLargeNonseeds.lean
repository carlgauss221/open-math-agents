import Erdos1052Z11AtMostTwoLargeElevenSeedPrimes
import Erdos1052Z11SingleNonseedExactlyTwoLargeEleven
import Erdos1052Z11SmallBinarySupportForTwoLargeEleven
import Erdos1052Z11LargeSophieCorrectionResidues
import Erdos1052Z11ThreeLargeElevenResidueChecks
import Erdos1052Z11TwoLargeBinarySophieCofactors
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11AtLeastTwoLargeNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedExactlyTwoLargeEleven
  (core45_single_nonseed_has_exactly_two_large_eleven)
open OMA.Erdos1052Z11AtMostTwoLargeElevenSeedPrimes
  (core45_no_large_nonseed_divisor_of_single core45_sophie_correction_bound_of_no_large_nonseed_divisor)
open OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven
  (twoLargeElevenBinaryHalves core45_small_binary_support_le_135_at_two_large_eleven)
open OMA.Erdos1052Z11LargeSophieCorrectionResidues (sophie_correction_not_dvd_at_353)
open OMA.Erdos1052Z11ThreeLargeElevenResidueChecks (sophie_correction_not_dvd_at_190)
open OMA.Erdos1052Z11TwoLargeBinarySophieCofactors (core45_single_sophie_cofactors)
open OMA.Erdos1052Z11NearExcludeFiveLargeAtEighteen (core45_six_large_at_eighteen)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11SixLargeCasesBelow2764
  (core45_binary_ge_5314_at_six_large core45_binary_cases_with_mod_eight_of_le_5832)
open OMA.Erdos1052Z11SixLargeBinaryBound (core45_m_lt_28406_at_six_large)
open OMA.Erdos1052Z11SixLargeHalfPrime (core45_binary_half_prime_at_six_large)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)

set_option exponentiation.threshold 5000

private theorem raw_sophie_blocks_ge {s : ℕ} (hs : 3 ≤ s) :
    (2 : ℕ) ^ (s - 1) ≤ sophieMinus s ∧ (2 : ℕ) ^ (s - 1) ≤ sophiePlus s := by
  have hMid : (2 : ℕ) ^ ((s + 1) / 2) ≤ 2 ^ (s - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hDouble : (2 : ℕ) ^ s = 2 ^ (s - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  constructor
  · rw [sophieMinus, hDouble]
    apply Nat.le_sub_of_add_le
    calc
      _ ≤ (2 : ℕ) ^ (s - 1) + 2 ^ (s - 1) := Nat.add_le_add_left hMid _
      _ ≤ _ := by rw [Nat.mul_two]; exact Nat.le_succ _
  · rw [sophiePlus, hDouble, Nat.mul_two]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem dvd_of_sophie_correction_cut {F d k : ℕ}
    (hF : 10 * 11 ^ (k - 1) * 10 ^ 555 < F)
    (hCorrection : ∃ j, 11 ^ j ∣ F + d ∧ F + d ≤ 10 * 11 ^ j * 10 ^ 555) :
    11 ^ k ∣ F + d := by
  obtain ⟨j, hj, hCap⟩ := hCorrection
  have hPower : k ≤ j := by
    by_contra! hShort
    have hLe := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ))
      (by omega : j ≤ k - 1)
    exact hF.not_ge ((Nat.le_add_right F d).trans
      (hCap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLe))))
  exact (pow_dvd_pow 11 hPower).trans hj

private theorem binary_half_mem_of_middle_interval {s : ℕ} (hs : s.Prime)
    (hsLo : 2917 ≤ s) (hsHi : s < 3066) (hsMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ twoLargeElevenBinaryHalves := by
  interval_cases s <;> norm_num at hsMod <;> norm_num at hs <;>
    simp [twoLargeElevenBinaryHalves]

/-- With three large binary seed divisors, the large divisor of a singleton
Sophie factor has an exterior prime outside both seeds dividing its successor. -/
theorem core45_three_large_binary_has_nonseed_successor_divisor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 18 → G.card ≤ 6 → B.card = 3 → ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T G m e X N B hCount hG hB
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Q := T.filter (fun p => p ∣ X)
  let s := m / 2
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hSmall : (∏ p ∈ S, p) ≤ 10 ^ 361 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hSmall442 := hSmall.trans (by decide +kernel : (10 : ℕ) ^ 361 ≤ 10 ^ 442)
  obtain ⟨p, hp, d, hdPos, hdCap, hdSign⟩ :=
    (core45_single_sophie_cofactors h hS hm4 he4 hb hCore hSmall442).2 hB
  refine ⟨p, hp, ?_⟩
  by_contra hNone
  have hNo (q : ℕ) (hq : q ∈ N) : ¬ q ∣ p + 1 := fun hDiv => hNone ⟨q, hq, hDiv⟩
  have hProduct : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 361 :=
    (Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_left
      (fun p _ => Nat.zero_le p)
      (fun p hp _ => (hPrimeT p (Finset.mem_filter.mp hp).1).pos)).trans hSmall
  have hmLo : 5314 ≤ m := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmHi : m < 28406 := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsHi : s ≤ 14202 := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s, m]; omega)
  obtain ⟨hMinus, hPlus⟩ := raw_sophie_blocks_ge (by omega : 3 ≤ s)
  have contradiction_of_cut {k : ℕ}
      (hPower : 10 * 11 ^ (k - 1) * 10 ^ 555 < (2 : ℕ) ^ (s - 1))
      (hNoMinus : ¬ 11 ^ k ∣ sophieMinus s + d)
      (hNoPlus : ¬ 11 ^ k ∣ sophiePlus s + d) : False := by
    rcases hdSign with hdMinus | hdPlus
    · apply hNoMinus
      exact dvd_of_sophie_correction_cut (hPower.trans_le hMinus)
        (core45_sophie_correction_bound_of_no_large_nonseed_divisor
          h hS hm4 he4 hb hCore hCount hp hNo hdMinus hdCap)
    · apply hNoPlus
      exact dvd_of_sophie_correction_cut (hPower.trans_le hPlus)
        (core45_sophie_correction_bound_of_no_large_nonseed_divisor
          h hS hm4 he4 hb hCore hCount hp hNo hdPlus hdCap)
  by_cases hsLarge : 3066 ≤ s
  · have hdHi : d ≤ 5 * 10 ^ 361 := hdCap.trans (Nat.mul_le_mul_left 5 hProduct)
    obtain ⟨hNoMinus, hNoPlus⟩ := sophie_correction_not_dvd_at_353 hsOdd hsLarge hsHi hdPos hdHi
    exact contradiction_of_cut
      ((by decide +kernel : 10 * 11 ^ (353 - 1) * 10 ^ 555 < (2 : ℕ) ^ 3065).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))) hNoMinus hNoPlus
  have hsMem : s ∈ twoLargeElevenBinaryHalves := by
    by_cases hmSmall : m ≤ 5832
    · have hmCases := core45_binary_cases_with_mod_eight_of_le_5832
        h hS hm4 he4 hb hCore hmSmall hCount hG
      have hsCases : s = 2657 ∨ s = 2659 := by dsimp only [s]; omega
      rcases hsCases with hEq | hEq <;> rw [hEq] <;> decide +kernel
    · have hsPrime : s.Prime := core45_binary_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
      have hsMod : s % 8 = 1 ∨ s % 8 = 3 :=
        core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
      exact binary_half_mem_of_middle_interval hsPrime (by dsimp only [s]; omega) (by omega) hsMod
  have hLittle := core45_small_binary_support_le_135_at_two_large_eleven
    h hS hm4 he4 hb hCore hCount hsMem
  have hdHi : d ≤ 10 ^ 181 := hdCap.trans
    ((Nat.mul_le_mul_left 5 hLittle).trans (by decide +kernel))
  obtain ⟨hNoMinus, hNoPlus⟩ := sophie_correction_not_dvd_at_190 hsOdd hsLo hsHi hdPos hdHi
  exact contradiction_of_cut
    ((by decide +kernel : 10 * 11 ^ (190 - 1) * 10 ^ 555 < (2 : ℕ) ^ 2502).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))) hNoMinus hNoPlus

/-- There are two or three large exterior primes outside the two seed
supports in either core under the stated exterior counts. -/
theorem core45_two_or_three_large_nonseeds_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card ∧ N.card ≤ 3 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  change T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card ∧ N.card ≤ 3
  intro hCount hG
  obtain ⟨_, _, _, hNonempty, hNHi, _⟩ := core45_six_large_nonseed_weight_budget_1408
    h hS hm4 he4 hb hCore hCount hG
  refine ⟨?_, hNHi⟩
  by_contra! hShort
  have hNPos : 0 < N.card := Finset.card_pos.mpr hNonempty
  have hN : N.card = 1 := by omega
  have hE : E.card = 2 := core45_single_nonseed_has_exactly_two_large_eleven
    h hS hm4 he4 hb hCore hCount hG hN
  have hGLo : 6 ≤ G.card := core45_six_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (Finset.mem_filter.mp hp).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide +kernel : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPartition, hBE, hBN, hEN⟩ :=
    large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hCard := congrArg Finset.card hPartition
  rw [Finset.card_union_of_disjoint hBEN, Finset.card_union_of_disjoint hBE] at hCard
  change G.card = B.card + E.card + N.card at hCard
  have hB : B.card = 3 := by omega
  obtain ⟨p, hp, q, hq, hDiv⟩ :=
    core45_three_large_binary_has_nonseed_successor_divisor h hS hm4 he4 hb hCore hCount hG hB
  exact core45_no_large_nonseed_divisor_of_single h hS hm4 he4 hb hCore hCount hG hN hp q hq hDiv

#print axioms core45_three_large_binary_has_nonseed_successor_divisor
#print axioms core45_two_or_three_large_nonseeds_at_six_large

end OMA.Erdos1052Z11AtLeastTwoLargeNonseeds
