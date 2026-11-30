import Erdos1052Z11FarSixteenHalfIndexCases
import Erdos1052Z11FarSixteenElevenSupplier
import Erdos1052Z11ElevenSupplierResidueBound
import Erdos1052Z11FarJointPairObstruction
import Erdos1052Z11Core45ExteriorParity
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExcludeSixteenExterior

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarSixteenBinary8850 (core45_far_sixteen_binary_lt_8850)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11FarSixteenEleven2764
  (three_seed_tail_nonseed_joint_dvd three_seed_tail_successor_eleven_weight_le_806)
open OMA.Erdos1052Z11FarSixteenHalfIndexCases (core45_far_sixteen_half_indices_mem)
open OMA.Erdos1052Z11FarSixteenElevenSupplier (core45_far_sixteen_eleven_representative_supplies)
open OMA.Erdos1052Z11ElevenSupplierResidueBound (eleven_supplier_joint_residue_bound)
open OMA.Erdos1052Z11FarJointPairObstruction (far_sixteen_joint_pair_obstruction)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_eighteen_exteriors_of_gt_sixteen)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

/-- The twelve-prime prefix has one product budget for both successor
valuations. This bound and the eleven supplier congruence exclude the
remaining finite pairs at sixteen exterior primes. -/
theorem core45_far_more_than_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    16 < T.card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  change 16 < T.card
  by_contra! hCount
  obtain ⟨_, hs, ht⟩ := core45_far_sixteen_half_indices_mem h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨tail, hSupply, hrFloor⟩ :=
    core45_far_sixteen_eleven_representative_supplies h hS hm4 he4 hb hCore hAbsent hCount
  let c := tail.elevenPrime
  let d := tail.elevenCofactor
  let r := tail.nonseedPrime
  let A := (1 + 11 ^ e) / 122
  let B := (2 : ℕ) ^ (m - 3054) * 11 ^ (e - 1663)
  let D := (2 : ℕ) ^ (m - 382) * 11 ^ (e - 886)
  let C := (2 : ℕ) ^ 12 * 10 ^ 806
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmHi : m < 8850 := core45_far_sixteen_binary_lt_8850 h hS hm4 he4 hb hCore hAbsent hCount
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hB : B ∣ r + 1 := three_seed_tail_nonseed_joint_dvd tail hm4 hmLo hmHi heLo
  let w := padicValNat 11 (tail.minusPrime + 1) + padicValNat 11 (tail.plusPrime + 1) +
    padicValNat 11 (c + 1)
  have hW : w ≤ 806 := three_seed_tail_successor_eleven_weight_le_806 tail hm4 hmLo hmHi heLo
  have hD : D ≤ (r + 1) * C := calc
    _ ≤ 2 ^ (m - 382) * 11 ^ (e - (80 + w)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := tail.joint_successor_size
  have hAEq : A = c * d := by
    dsimp only [A, e, c, d]
    rw [tail.eleven_eq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 122)]
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hOdd (p : ℕ) (hp : p ∈ T \ tail.smallPrimes) : Odd p := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    exact (hP p hpP).1.odd_of_ne_two (hP p hpP).2
  have hrOdd : Odd r := hOdd r (by rw [tail.tail_eq]; simp [r])
  have hcOdd : Odd c := hOdd c (by rw [tail.tail_eq]; simp [c])
  obtain ⟨l, hSource⟩ := hSupply
  have hRequired : (2 * B - A % (2 * B)) * (2 * D - 3 * C) ≤ 3 * A * C := by
    rw [hAEq]
    exact eleven_supplier_joint_residue_bound tail.eleven_cofactor_pos hrFloor hSource hB hrOdd hcOdd hD
  have hmEq : 2 * (padicValNat 2 n / 2) = m := by dsimp only [m]; omega
  have heEq : 2 * (n.factorization 11 / 2) = e := by dsimp only [e]; omega
  have hObstruction := far_sixteen_joint_pair_obstruction hs ht
  dsimp only at hObstruction
  rw [hmEq, heEq] at hObstruction
  exact hObstruction hRequired

/-- Both far 45-prime cores require at least eighteen exterior simple primes. -/
theorem core45_far_eighteen_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    18 ≤ T.card :=
  core45_eighteen_exteriors_of_gt_sixteen h hS hm4 he4 hb hCore
    (core45_far_more_than_sixteen h hS hm4 he4 hb hCore hAbsent)

end OMA.Erdos1052Z11FarExcludeSixteenExterior
