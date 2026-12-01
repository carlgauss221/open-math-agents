import Erdos1052Z11FarMiddleElevenSingle
import Erdos1052Z11FarThreeNonseedsElevenPower
import Erdos1052Z11FarCloseTwoBinaryMiddleWindow
import Erdos1052Z11FarTwoNonseedsHeavyChain

namespace OMA.Erdos1052Z11FarBinaryElevenLinearBounds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)
open OMA.Erdos1052Z11FarTwoNonseedsHeavyChain (core45_far_eleven_pow_bound_of_at_most_two_nonseeds)
open OMA.Erdos1052Z11FarThreeNonseedsElevenPower (core45_far_eleven_pow_bound_of_at_most_three_nonseeds)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- The comparison 11^37 < 2^128 turns a power inequality into an integer inequality. -/
private theorem linear_bound_of_eleven_power {k e : ℕ} (he : 0 < e)
    (h : (2 : ℕ) ^ k ≤ 1 + 11 ^ e) : 37 * k < 128 * e + 37 := by
  have hDouble : 1 + (11 : ℕ) ^ e ≤ 2 * 11 ^ e := by
    have hOne : 1 ≤ (11 : ℕ) ^ e := Nat.one_le_pow _ _ (by decide)
    omega
  have hPowers : (2 : ℕ) ^ (37 * k) < 2 ^ (128 * e + 37) := calc
    _ = (2 ^ k) ^ 37 := by rw [← pow_mul, Nat.mul_comm k 37]
    _ ≤ (1 + 11 ^ e) ^ 37 := pow_le_pow_left' h 37
    _ ≤ (2 * 11 ^ e) ^ 37 := pow_le_pow_left' hDouble 37
    _ = 2 ^ 37 * (11 ^ 37) ^ e := by
      simp only [mul_pow, ← pow_mul, Nat.mul_comm e 37]
    _ < 2 ^ 37 * (2 ^ 128) ^ e := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by decide +kernel) he.ne') (by decide)
    _ = 2 ^ (128 * e + 37) := by rw [← pow_mul, ← pow_add, Nat.add_comm 37]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPowers

/-- At least three binary seed primes limit the number of large nonseeds.
The stronger exponent inequality holds when the eleven seed has two large primes. -/
theorem core45_far_binary_eleven_linear_bounds {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → 26530 ≤ m →
      37 * m ≤ 384 * e + 48467 ∧ (2 ≤ E.card → 37 * m ≤ 256 * e + 48542) := by
  intro P T G m e E hCount hm
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have he : 0 < e := by omega
  have hE : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  have hB : 3 ≤ B.card := core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := by
    have hpT := (Finset.mem_filter.mp hp).1
    have hpP := (Finset.mem_sdiff.mp hpT).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrime hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hCounts := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCounts
  change G.card = B.card + E.card + N.card at hCounts
  have hCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hGeneral : (2 : ℕ) ^ (m / 3 - 435) ≤ 1 + 11 ^ e :=
    core45_far_eleven_pow_bound_of_at_most_three_nonseeds h hS hm4 he4 hb hCore hAbsent
      hCount hm (show N.card ≤ 3 by omega)
  have hGeneralLinear := linear_bound_of_eleven_power he hGeneral
  refine ⟨by omega, fun hTwo => ?_⟩
  have hStronger : (2 : ℕ) ^ (m / 2 - 655) ≤ 1 + 11 ^ e :=
    core45_far_eleven_pow_bound_of_at_most_two_nonseeds h hS hm4 he4 hb hCore hAbsent
      hCount hm (show N.card ≤ 2 by omega)
  have hStrongerLinear := linear_bound_of_eleven_power he hStronger
  omega

/-- An eleven exponent up to 3642 gives a tighter ceiling on the binary exponent. -/
theorem core45_far_m_le_39106_of_e_le_3642 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → n.factorization 11 ≤ 3642 → padicValNat 2 n ≤ 39106 := by
  intro P T hCount he
  by_cases hm : 26530 ≤ padicValNat 2 n
  · have hBound := (core45_far_binary_eleven_linear_bounds h hS hm4 he4 hb hCore hAbsent hCount hm).1
    omega
  · omega

#print axioms core45_far_binary_eleven_linear_bounds
#print axioms core45_far_m_le_39106_of_e_le_3642

end OMA.Erdos1052Z11FarBinaryElevenLinearBounds
