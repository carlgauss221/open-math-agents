import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11SingleNonseedBinaryGapConstantsAtTwenty

set_option exponentiation.threshold 40000

def binaryGapScaleAtTwenty (M : ℕ) : ℕ :=
  1022 * (10 ^ 194 * M) + 1

theorem binary_gap_scale_gt (M : ℕ) :
    1022 * (10 ^ 194 * M) < binaryGapScaleAtTwenty M :=
  Nat.lt_succ_self _

/-- The gap comparisons for the distant exterior profiles. -/
theorem single_nonseed_binary_gap_constants_far :
    (binaryGapScaleAtTwenty (10 ^ 445)) ^ 4 + 1 < 2 ^ (32822 - 1373) ∧
      5 * (10 ^ 445 * binaryGapScaleAtTwenty (10 ^ 445) *
        (binaryGapScaleAtTwenty (10 ^ 445)) ^ 2) *
        (binaryGapScaleAtTwenty (10 ^ 445)) ^ 4 < 2 ^ (2 * (32822 / 4)) := by
  decide +kernel

/-- The gap comparisons for the larger small-exterior product bound. -/
theorem single_nonseed_binary_gap_constants_near :
    (binaryGapScaleAtTwenty (10 ^ 503)) ^ 4 + 1 < 2 ^ (35906 - 1373) ∧
      5 * (10 ^ 503 * binaryGapScaleAtTwenty (10 ^ 503) *
        (binaryGapScaleAtTwenty (10 ^ 503)) ^ 2) *
        (binaryGapScaleAtTwenty (10 ^ 503)) ^ 4 < 2 ^ (2 * (35906 / 4)) := by
  decide +kernel

#print axioms binary_gap_scale_gt
#print axioms single_nonseed_binary_gap_constants_far
#print axioms single_nonseed_binary_gap_constants_near

end OMA.Erdos1052Z11SingleNonseedBinaryGapConstantsAtTwenty
