import Erdos1052Z11FarBinaryHalfIndexExtraSieve
import Erdos1052Z11FarSixteenElevenHalfIndexSieve

namespace OMA.Erdos1052Z11FarJointPairObstruction

open OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve (furtherBinarySurvivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 9000

private def binaryList : List ℕ := [
  2557, 2591, 2657, 2659, 2693, 2797, 2897, 2971, 3011, 3041,
  3083, 3217, 3251, 3373, 3389, 3533, 3613, 3677, 3733, 3761,
  3823, 3917, 3989, 4019, 4021, 4093, 4153, 4243, 4339]

private def elevenList : List ℕ := [
  419, 421, 449, 457, 503, 521, 569, 587, 607, 613,
  641, 647, 787, 811, 823, 827, 829, 839, 863, 953,
  977, 1061, 1097, 1181, 1223, 1229, 1279, 1283, 1361]

private theorem binary_list_exact : furtherBinarySurvivors = binaryList.toFinset := by
  decide +kernel

private theorem eleven_list_exact : elevenSurvivors = elevenList.toFinset := by
  decide +kernel

private def checkPair (s t : ℕ) : Bool :=
  let A := (1 + 11 ^ (2 * t)) / 122
  let B := 2 ^ (2 * s - 3054) * 11 ^ (2 * t - 1663)
  let D := 2 ^ (2 * s - 382) * 11 ^ (2 * t - 886)
  let C := (2 : ℕ) ^ 12 * 10 ^ 806
  decide (¬ (2 * B - A % (2 * B)) * (2 * D - 3 * C) ≤ 3 * A * C)

private def checkRow (s : ℕ) : Bool := elevenList.all (checkPair s)

private theorem row_2557 : checkRow 2557 = true := by decide +kernel

private theorem row_2591 : checkRow 2591 = true := by decide +kernel

private theorem row_2657 : checkRow 2657 = true := by decide +kernel

private theorem row_2659 : checkRow 2659 = true := by decide +kernel

private theorem row_2693 : checkRow 2693 = true := by decide +kernel

private theorem row_2797 : checkRow 2797 = true := by decide +kernel

private theorem row_2897 : checkRow 2897 = true := by decide +kernel

private theorem row_2971 : checkRow 2971 = true := by decide +kernel

private theorem row_3011 : checkRow 3011 = true := by decide +kernel

private theorem row_3041 : checkRow 3041 = true := by decide +kernel

private theorem row_3083 : checkRow 3083 = true := by decide +kernel

private theorem row_3217 : checkRow 3217 = true := by decide +kernel

private theorem row_3251 : checkRow 3251 = true := by decide +kernel

private theorem row_3373 : checkRow 3373 = true := by decide +kernel

private theorem row_3389 : checkRow 3389 = true := by decide +kernel

private theorem row_3533 : checkRow 3533 = true := by decide +kernel

private theorem row_3613 : checkRow 3613 = true := by decide +kernel

private theorem row_3677 : checkRow 3677 = true := by decide +kernel

private theorem row_3733 : checkRow 3733 = true := by decide +kernel

private theorem row_3761 : checkRow 3761 = true := by decide +kernel

private theorem row_3823 : checkRow 3823 = true := by decide +kernel

private theorem row_3917 : checkRow 3917 = true := by decide +kernel

private theorem row_3989 : checkRow 3989 = true := by decide +kernel

private theorem row_4019 : checkRow 4019 = true := by decide +kernel

private theorem row_4021 : checkRow 4021 = true := by decide +kernel

private theorem row_4093 : checkRow 4093 = true := by decide +kernel

private theorem row_4153 : checkRow 4153 = true := by decide +kernel

private theorem row_4243 : checkRow 4243 = true := by decide +kernel

private theorem row_4339 : checkRow 4339 = true := by decide +kernel

private theorem row_checked {s : ℕ} (hs : s ∈ binaryList) : checkRow s = true := by
  simp only [binaryList, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_2557
  · exact row_2591
  · exact row_2657
  · exact row_2659
  · exact row_2693
  · exact row_2797
  · exact row_2897
  · exact row_2971
  · exact row_3011
  · exact row_3041
  · exact row_3083
  · exact row_3217
  · exact row_3251
  · exact row_3373
  · exact row_3389
  · exact row_3533
  · exact row_3613
  · exact row_3677
  · exact row_3733
  · exact row_3761
  · exact row_3823
  · exact row_3917
  · exact row_3989
  · exact row_4019
  · exact row_4021
  · exact row_4093
  · exact row_4153
  · exact row_4243
  · exact row_4339

/-- Every pair left by the two finite sieves violates the joint seed inequality. -/
theorem far_sixteen_joint_pair_obstruction {s t : ℕ}
    (hs : s ∈ furtherBinarySurvivors) (ht : t ∈ elevenSurvivors) :
    let A := (1 + 11 ^ (2 * t)) / 122
    let B := 2 ^ (2 * s - 3054) * 11 ^ (2 * t - 1663)
    let D := 2 ^ (2 * s - 382) * 11 ^ (2 * t - 886)
    let C := (2 : ℕ) ^ 12 * 10 ^ 806
    ¬ (2 * B - A % (2 * B)) * (2 * D - 3 * C) ≤ 3 * A * C := by
  rw [binary_list_exact] at hs
  rw [eleven_list_exact] at ht
  have hRow : elevenList.all (checkPair s) = true := row_checked (List.mem_toFinset.mp hs)
  have hCheck : checkPair s t = true := List.all_eq_true.mp hRow t (List.mem_toFinset.mp ht)
  unfold checkPair at hCheck
  exact of_decide_eq_true hCheck

end OMA.Erdos1052Z11FarJointPairObstruction
