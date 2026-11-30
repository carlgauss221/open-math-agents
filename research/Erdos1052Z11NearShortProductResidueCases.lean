import Erdos1052Z11NearSixteenLowHalfIndices
import Erdos1052Z11FarSixteenElevenHalfIndexSieve

namespace OMA.Erdos1052Z11NearShortProductResidueCases

open OMA.Erdos1052Z11NearSixteenLowHalfIndices (nearRefinedLowBinarySurvivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 6000

private def binaryList : List ℕ := [2557, 2591, 2657, 2659]

private def elevenList : List ℕ := [
  419, 421, 449, 457, 503, 521, 569, 587, 607, 613,
  641, 647, 787, 811, 823, 827, 829, 839, 863]

private theorem binary_list_exact :
    nearRefinedLowBinarySurvivors = binaryList.toFinset := by
  decide +kernel

private theorem eleven_list_exact :
    elevenSurvivors.filter (fun t => t < 908) = elevenList.toFinset := by
  decide +kernel

private def checkPair (s t : ℕ) : Bool :=
  let A := (1 + 11 ^ (2 * t)) / 122
  let B := 2 ^ (2 * s - 2945) * 11 ^ (2 * t - 1590)
  let D := 2 ^ (2 * s - 382) * 11 ^ (2 * t - 850)
  let C := (2 : ℕ) ^ 12 * 10 ^ 768
  decide (3 * A * C < (2 * B - A % (2 * B)) * (2 * D - 3 * C))

private theorem all_pairs_checked :
    (binaryList.all fun s => elevenList.all (checkPair s)) = true := by
  decide +kernel

/-- The residue inequality fails for every retained pair in the short-prefix case. -/
theorem near_short_product_pair_residue_gt {s t : ℕ}
    (hs : s ∈ nearRefinedLowBinarySurvivors) (ht : t ∈ elevenSurvivors) (htHi : t < 908) :
    let A := (1 + 11 ^ (2 * t)) / 122
    let B := 2 ^ (2 * s - 2945) * 11 ^ (2 * t - 1590)
    let D := 2 ^ (2 * s - 382) * 11 ^ (2 * t - 850)
    let C := (2 : ℕ) ^ 12 * 10 ^ 768
    3 * A * C < (2 * B - A % (2 * B)) * (2 * D - 3 * C) := by
  rw [binary_list_exact] at hs
  have htMem : t ∈ elevenList.toFinset := by
    rw [← eleven_list_exact]
    exact Finset.mem_filter.mpr ⟨ht, htHi⟩
  have hRow : elevenList.all (checkPair s) = true :=
    List.all_eq_true.mp all_pairs_checked s (List.mem_toFinset.mp hs)
  have hCheck : checkPair s t = true :=
    List.all_eq_true.mp hRow t (List.mem_toFinset.mp htMem)
  unfold checkPair at hCheck
  exact of_decide_eq_true hCheck

end OMA.Erdos1052Z11NearShortProductResidueCases
