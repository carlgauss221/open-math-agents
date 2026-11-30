import Erdos1052Z11FarSixteenElevenShort
import Erdos1052Z11FarThreeSeedSuccessorObstruction
import Erdos1052Z11LargePrimePairSuccessor
import Erdos1052Z11SophieBinaryElevenResidues14925

namespace OMA.Erdos1052Z11FarSixteenBinary14200

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSixteenElevenShort (core45_far_sixteen_binary_lt_29850)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11FarThreeSeedSuccessorObstruction (SeedSuccessorElevenBudget core45_far_sixteen_no_balance_of_eleven_budget)
open OMA.Erdos1052Z11LargePrimePairSuccessor (eleven_seed_successor_weight_le_776)
open OMA.Erdos1052Z11SophieBinaryElevenResidues14925 (sophie_factors_add_not_dvd_eleven_14925)

set_option exponentiation.threshold 12000

private theorem binary_prime_eleven_weight_le {F p d : ℕ}
    (hEq : F = p * d) (hResidue : ¬ 11 ^ 790 ∣ F + d) :
    padicValNat 11 (p + 1) ≤ 789 := by
  by_contra! hWeight
  have hDvd := (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero p)).2 hWeight
  have hFact : (p + 1) * d = F + d := by rw [hEq]; ring
  exact hResidue (hFact ▸ (dvd_mul_of_dvd_left hDvd d))

/-- The twelve-prime prefix and the two successor valuations exclude
all binary exponents in the upper part of the certified interval. -/
theorem core45_far_sixteen_binary_lt_14200 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n < 14200 := by
  dsimp only
  intro hCount
  by_contra! hmLo
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  change 14200 ≤ m at hmLo
  have hmHi : m < 29850 := core45_far_sixteen_binary_lt_29850 h hS hm4 he4 hb hCore hAbsent hCount
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hsLo : 7100 ≤ s := by dsimp only [s]; omega
  have hsHi : s < 14925 := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hBBudget : SeedSuccessorElevenBudget s e 2354 := by
    intro u v c da dd dc j k hdaPos hddPos hdcPos hProd _hjPos hj _hkPos hk haEq hdEq hcEq
    have hPC : 0 < da * dd * dc := Nat.mul_pos (Nat.mul_pos hdaPos hddPos) hdcPos
    have hda := (Nat.le_of_dvd hPC ((dvd_mul_right da dd).trans (dvd_mul_right (da * dd) dc))).trans hProd
    have hdd := (Nat.le_of_dvd hPC ((dvd_mul_left dd da).trans (dvd_mul_right (da * dd) dc))).trans hProd
    have hdc := (Nat.le_of_dvd hPC (dvd_mul_left dc (da * dd))).trans hProd
    have hua := binary_prime_eleven_weight_le haEq
      (sophie_factors_add_not_dvd_eleven_14925 hsLo hsHi hsOdd (Nat.mul_le_mul hj hda)).1
    have hvd := binary_prime_eleven_weight_le hdEq
      (sophie_factors_add_not_dvd_eleven_14925 hsLo hsHi hsOdd (Nat.mul_le_mul hk hdd)).2
    have hc := eleven_seed_successor_weight_le_776 (show 777 ≤ e by omega) hdc hcEq
    omega
  have hPower : 11 ^ (2354 + 858) ≤ (2 : ℕ) ^ (m - 3054) :=
    (by decide +kernel : (11 : ℕ) ^ 3212 ≤ 2 ^ 11146).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  exact core45_far_sixteen_no_balance_of_eleven_budget h hS hm4 he4 hb hCore hAbsent
    (by omega) hPower hBBudget hCount

end OMA.Erdos1052Z11FarSixteenBinary14200
