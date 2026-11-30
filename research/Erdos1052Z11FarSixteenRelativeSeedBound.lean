import Erdos1052Z11FarExcludeShortElevenAtSixteen
import Erdos1052Z11FarSixteenHalfIndexCounts
import Erdos1052Z11FarShortElevenTwoNonseed
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenRelativeSeedBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11FarShortElevenTwoNonseed (core45_two_nonseed_above_two_e61_of_eleven_lt_binary)
open OMA.Erdos1052Z11FarShortElevenFiveLarge (core45_far_five_large_with_partition_of_prefix)
open OMA.Erdos1052Z11FarShortElevenEleventhExterior (core45_far_prefix_bounds_of_five_large)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen
  (core45_far_eleven_ge_838_at_sixteen core45_far_impossible_of_eleven_lt_binary_relative)
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 14000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 1800

/-- With at most sixteen far exteriors, the eleven seed bounds the binary
valuation for both 45-prime cores. -/
theorem core45_far_sixteen_relative_seed_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      2 ^ (padicValNat 2 n / 2 - 700) ≤ 1 + 11 ^ n.factorization 11 ∧
      padicValNat 2 n ≤ 7 * n.factorization 11 + 1400 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 16 → 2 ^ (m / 2 - 700) ≤ 1 + 11 ^ e ∧ m ≤ 7 * e + 1400
  intro hCount
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hRelative : 2 ^ (m / 2 - 700) ≤ 1 + 11 ^ e := by
    by_contra! hRel
    obtain ⟨U, hU, hUCard, hUSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
    have hUWeight : (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 873 := calc
      _ ≤ ∑ _p ∈ U, (97 : ℕ) := Finset.sum_le_sum fun p hp =>
        binary_weight_le_of_bound (hUSmall p hp) (by decide +kernel)
      _ = 9 * 97 := by simp [hUCard]
      _ = 873 := by decide
    obtain ⟨N, hN, hNCard, hNInfo⟩ := core45_two_nonseed_above_two_e61_of_eleven_lt_binary
      h hS hm4 he4 hb hCore hRel hCount hU hUCard hUSmall hUWeight
    have hYBig : (10 : ℕ) ^ 264 * (4 * 10 ^ 60) ^ 3 < (1 + 11 ^ e) / 122 :=
      (by decide +kernel : (10 : ℕ) ^ 264 * (4 * 10 ^ 60) ^ 3 < (1 + 11 ^ 838) / 122).trans_le
        (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heLo) 1))
    have hH5 := core45_far_five_large_with_partition_of_prefix (M := 10 ^ 264)
      h hS hm4 he4 hb hCore hCount hU hUCard
      (fun p hp => (hUSmall p hp).trans (by decide))
      (nine_short_primes_product_le hUCard hUSmall) le_rfl hN hNCard hNInfo hYBig
    have hFive := hH5
    obtain ⟨H, hH, hHCard, hHBig, _⟩ := hFive
    have hU11 := (core45_far_prefix_bounds_of_five_large h hS hm4 he4 hb hCore hAbsent
      hCount hH hHCard hHBig).2
    exact core45_far_impossible_of_eleven_lt_binary_relative h hS hm4 he4 hb hCore
      hRel hCount hU11 hH5
  have heEven : 2 * (e / 2) = e := by
    change e % 4 = 2 at he4
    omega
  have hElevenPow : (11 : ℕ) ^ e < 2 ^ (7 * (e / 2)) := calc
    _ = (11 ^ 2) ^ (e / 2) := by rw [← pow_mul, heEven]
    _ < (2 ^ 7) ^ (e / 2) := Nat.pow_lt_pow_left (by decide) (by omega)
    _ = _ := (pow_mul _ _ _).symm
  have hElevenUpper : (1 + 11 ^ e : ℕ) ≤ 2 ^ (7 * (e / 2)) := by
    rw [Nat.add_comm]
    exact Nat.succ_le_of_lt hElevenPow
  have hExp : m / 2 - 700 ≤ 7 * (e / 2) :=
    (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hRelative.trans hElevenUpper)
  refine ⟨hRelative, ?_⟩
  change m % 4 = 2 at hm4
  omega

end OMA.Erdos1052Z11FarSixteenRelativeSeedBound
