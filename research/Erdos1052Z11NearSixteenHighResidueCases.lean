import Erdos1052Z11FarBinaryHalfIndexSieve
import Erdos1052Z11FarSixteenElevenHalfIndexSieve

namespace OMA.Erdos1052Z11NearSixteenHighResidueCases

open OMA.Erdos1052Z11FarBinaryHalfIndexSieve (binarySurvivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 7000

private def binaryList : List ℕ := [2897, 2971, 3011, 3019, 3041, 3083, 3217, 3251]

private def elevenList : List ℕ := [
  419, 421, 449, 457, 503, 521, 569, 587, 607, 613,
  641, 647, 787, 811, 823, 827, 829, 839, 863, 953, 977]

private theorem binary_list_exact :
    binarySurvivors.filter (fun s => 2850 ≤ s ∧ s < 3275) = binaryList.toFinset := by
  decide +kernel

private theorem eleven_list_exact :
    elevenSurvivors.filter (fun t => 419 ≤ t ∧ t < 1006) = elevenList.toFinset := by
  decide +kernel

private def checkPair (s t : ℕ) : Bool :=
  let A := (1 + 11 ^ (2 * t)) / 122
  let D := 2 ^ (2 * s - 382) * 11 ^ (2 * t - 932)
  let B := 2 ^ (2 * s - 3273) * 11 ^ (2 * t - 1773)
  let C := (2 : ℕ) ^ 12 * 10 ^ 872
  decide (3 * A * C < (2 * B - A % (2 * B)) * (2 * D - 3 * C))

private theorem all_pairs_checked :
    (binaryList.all fun s => elevenList.all (checkPair s)) = true := by
  decide +kernel

/-- Each pair of retained half-indices in the stated ranges exceeds the residue bound. -/
theorem near_sixteen_high_pair_residue_gt {s t : ℕ}
    (hs : s ∈ binarySurvivors) (hsLo : 2850 ≤ s) (hsHi : s < 3275)
    (ht : t ∈ elevenSurvivors) (htLo : 419 ≤ t) (htHi : t < 1006) :
    let A := (1 + 11 ^ (2 * t)) / 122
    let D := 2 ^ (2 * s - 382) * 11 ^ (2 * t - 932)
    let B := 2 ^ (2 * s - 3273) * 11 ^ (2 * t - 1773)
    let C := (2 : ℕ) ^ 12 * 10 ^ 872
    3 * A * C < (2 * B - A % (2 * B)) * (2 * D - 3 * C) := by
  have hsMem : s ∈ binaryList.toFinset := by
    rw [← binary_list_exact]
    exact Finset.mem_filter.mpr ⟨hs, hsLo, hsHi⟩
  have htMem : t ∈ elevenList.toFinset := by
    rw [← eleven_list_exact]
    exact Finset.mem_filter.mpr ⟨ht, htLo, htHi⟩
  have hRow : elevenList.all (checkPair s) = true :=
    List.all_eq_true.mp all_pairs_checked s (List.mem_toFinset.mp hsMem)
  have hCheck : checkPair s t = true := List.all_eq_true.mp hRow t (List.mem_toFinset.mp htMem)
  unfold checkPair at hCheck
  exact of_decide_eq_true hCheck

end OMA.Erdos1052Z11NearSixteenHighResidueCases
