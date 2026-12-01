import Erdos1052Z11LowElevenSuccessorWeight
import Erdos1052Z11ShortElevenPairObstruction
import Erdos1052Z11LargeCombinedBinaryChain
import Erdos1052Z11FarShortElevenSlices
import Mathlib.Tactic.IntervalCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSupplierArithmetic1214And1294

open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)
open private correctionCoprimeCheck impossible_of_correction_coprime_check
  from Erdos1052Z11LowElevenSuccessorWeight
open private two_successor_factors_excluded from Erdos1052Z11ShortElevenPairObstruction
open private eleven_chain_impossible_of_residue_bounds from Erdos1052Z11LargeCombinedBinaryChain

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

/-- Cutoffs for a direct successor of the eleven supplier. -/
def middleElevenDirectWeightCutoff (e : ℕ) : ℕ :=
  if e = 1214 then 2091 else 2230

/-- Cutoffs for two distinct divisors of the eleven supplier's successor. -/
def middleElevenPairWeightCutoff (e : ℕ) : ℕ :=
  if e = 1214 then 3144 else 3352

/-- Cutoffs for a chain of two successors from the eleven supplier. -/
def middleElevenChainWeightCutoff (e : ℕ) : ℕ :=
  if e = 1214 then 3149 else 3358

private theorem correction_checks_at_1214 :
    correctionCoprimeCheck ((1 + 11 ^ 1214) / 122) (2 ^ 2091) = true := by
  unfold correctionCoprimeCheck
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  apply all_of_slices (size := 1024) (parts := 8)
  · decide
  · decide +kernel
  · intro i hi
    interval_cases i <;> decide +kernel

private theorem correction_checks_at_1294 :
    correctionCoprimeCheck ((1 + 11 ^ 1294) / 122) (2 ^ 2230) = true := by
  unfold correctionCoprimeCheck
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  apply all_of_slices (size := 1024) (parts := 3)
  · decide
  · decide +kernel
  · intro i hi
    interval_cases i <;> decide +kernel

/-- A direct divisor of the supplier's successor has binary weight below
the checked cutoff for its eleven exponent. -/
theorem middle_eleven_successor_weight_impossible {e d y r : ℕ}
    (he : e = 1214 ∨ e = 1294) (hd : (2 : ℕ) ^ 64 ≤ d) (hy : 1 ≤ y)
    (hSeed : d * y = (1 + 11 ^ e) / 122) (hDiv : r ∣ y + 1)
    (hPow : (2 : ℕ) ^ middleElevenDirectWeightCutoff e ∣ r + 1) : False := by
  have hdOne : 1 < d := (by decide : (1 : ℕ) < 2 ^ 64).trans_le hd
  rcases he with rfl | rfl
  · exact impossible_of_correction_coprime_check (by decide +kernel) correction_checks_at_1214
      hdOne hy hSeed hDiv hPow
  · exact impossible_of_correction_coprime_check (by decide +kernel) correction_checks_at_1294
      hdOne hy hSeed hDiv hPow

/-- Two direct successors of the eleven supplier have combined weight
below the pair cutoff for the corresponding exponent. -/
theorem middle_eleven_pair_impossible {e d y p q u v : ℕ}
    (he : e = 1214 ∨ e = 1294) (hWeight : middleElevenPairWeightCutoff e ≤ u + v)
    (hd : (2 : ℕ) ^ 64 ≤ d) (hy : 1 ≤ y) (hSeed : d * y = (1 + 11 ^ e) / 122)
    (hPair : p * q ∣ y + 1) (hpWeight : (2 : ℕ) ^ u ∣ p + 1)
    (hqWeight : (2 : ℕ) ^ v ∣ q + 1) : False := by
  have hu : u < middleElevenDirectWeightCutoff e := by
    by_contra! hLarge
    exact middle_eleven_successor_weight_impossible he hd hy hSeed
      ((Nat.dvd_mul_right p q).trans hPair) ((pow_dvd_pow 2 hLarge).trans hpWeight)
  have hv : v < middleElevenDirectWeightCutoff e := by
    by_contra! hLarge
    exact middle_eleven_successor_weight_impossible he hd hy hSeed
      ((Nat.dvd_mul_left q p).trans hPair) ((pow_dvd_pow 2 hLarge).trans hqWeight)
  let Y : ℕ := (1 + 11 ^ e) / 122
  let a : ℕ := if e = 1214 then 1054 else 1123
  let b : ℕ := if e = 1214 then 1052 else 1121
  obtain ⟨ha, hIndex, hPos, hCap, hResidue⟩ :
      1 ≤ a ∧ a + middleElevenDirectWeightCutoff e ≤ middleElevenPairWeightCutoff e + 1 ∧
        0 < Y ∧ 8 * Y ≤ 2 ^ (b + middleElevenPairWeightCutoff e) ∧ 2 ^ b < Y % 2 ^ a := by
    rcases he with rfl | rfl <;> decide +kernel
  have hScale : 8 * Y ≤ 2 ^ (b + (u + v)) :=
    hCap.trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add_left hWeight b))
  exact two_successor_factors_excluded ha (by omega) (by omega)
    hPos hScale hResidue hSeed hPair hpWeight hqWeight

/-- A two-step chain from an eleven supplier has combined binary weight
below the chain cutoff for its exponent. -/
theorem middle_eleven_chain_impossible {e y q r u v : ℕ}
    (he : e = 1214 ∨ e = 1294) (hWeight : middleElevenChainWeightCutoff e ≤ u + v)
    (hy : 0 < y) (hyDvd : y ∣ (1 + 11 ^ e) / 122)
    (hQPos : 0 < q) (hrOdd : Odd r) (hq : q ∣ y + 1) (hr : r ∣ q + 1)
    (hu : (2 : ℕ) ^ u ∣ q + 1) (hv : (2 : ℕ) ^ v ∣ r + 1) : False := by
  rcases he with rfl | rfl
  · exact eleven_chain_impossible_of_residue_bounds
      (W := 3149) (a := 1047) (b := 2098) (s := 1050) (t := 2100) hWeight (by decide)
      (by decide +kernel) (by decide +kernel) hy hyDvd hQPos hrOdd hq hr hu hv
  · exact eleven_chain_impossible_of_residue_bounds
      (W := 3358) (a := 1115) (b := 2233) (s := 1117) (t := 2242) hWeight (by decide)
      (by decide +kernel) (by decide +kernel) hy hyDvd hQPos hrOdd hq hr hu hv

#print axioms middle_eleven_successor_weight_impossible
#print axioms middle_eleven_pair_impossible
#print axioms middle_eleven_chain_impossible

end OMA.Erdos1052Z11ElevenSupplierArithmetic1214And1294
