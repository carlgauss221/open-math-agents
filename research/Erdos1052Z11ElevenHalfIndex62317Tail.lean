import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11ElevenHalfIndex62317Tail

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
  (indexSliceCheckFor index_slice_cases_of_checked_for)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck
  (elevenWitnessValidFor eleven_witness_dvd_of_check_for)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

/-- Prime indices in the new window without a selected small divisor witness. -/
def elevenHalfTailSurvivors62317 : List ℕ := [
  61403, 61409, 61441, 61559, 61561, 61583, 61603, 61609,
  61657, 61667, 61673, 61681, 61703, 61717, 61729, 61819,
  61837, 61861, 61909, 61949, 61961, 61967, 62053, 62071,
  62099, 62119, 62129, 62137, 62141, 62171, 62189, 62191,
  62201, 62297, 62311
]

private theorem slice_0_checked :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) 61391 rows = true := by
  refine ⟨[
  (61417, 97763826269), (61463, 10446497333), (61469, 5670638189),
  (61471, 18441301), (61483, 2213389), (61487, 6640597),
  (61493, 5903329), (61507, 5577208733), (61511, 4182749)], ?_⟩
  decide +kernel

private theorem slice_1_checked :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) 61519 rows = true := by
  refine ⟨[
  (61519, 10581269), (61543, 214908157), (61547, 10832273),
  (61553, 64015121), (61613, 3450329), (61627, 246509),
  (61631, 2405581193), (61637, 29367318473), (61643, 635169473)], ?_⟩
  decide +kernel

private theorem slice_2_checked :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) 61647 rows = true := by
  refine ⟨[
  (61651, 739813), (61687, 5067216929), (61723, 1481353),
  (61751, 287512657), (61757, 359178713)], ?_⟩
  decide +kernel

private theorem slice_3_checked :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) 61775 rows = true := by
  refine ⟨[
  (61781, 741373), (61813, 2179279129), (61843, 60358769),
  (61871, 23794844149), (61879, 48265621)], ?_⟩
  decide +kernel

private theorem slice_4_checked :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) 61903 rows = true := by
  refine ⟨[
  (61927, 19568933), (61933, 992166661), (61979, 10412473),
  (61981, 5454329), (61987, 2231533), (61991, 228126881),
  (62003, 89615168009), (62011, 17859169), (62017, 5457497)], ?_⟩
  decide +kernel

private theorem slice_5_checked :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) 62031 rows = true := by
  refine ⟨[
  (62039, 496313), (62047, 248189), (62057, 9680893),
  (62081, 440278453), (62143, 63634433), (62131, 2059794001117)], ?_⟩
  decide +kernel

private theorem slice_6_checked :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) 62159 rows = true := by
  refine ⟨[
  (62207, 381204497), (62213, 1244261), (62219, 1244381),
  (62233, 746797), (62273, 19429177)], ?_⟩
  decide +kernel

private theorem slice_7_checked :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) 62287 rows = true := by
  refine ⟨[
  (62303, 22429081), (62299, 959052486053)], ?_⟩
  decide +kernel

private theorem checked_slice {j : ℕ} (hj : j < 8) :
    ∃ rows, indexSliceCheckFor 62318 elevenHalfTailSurvivors62317
      (elevenWitnessValidFor 17) (61391 + 128 * j) rows = true := by
  interval_cases j
  · exact slice_0_checked
  · exact slice_1_checked
  · exact slice_2_checked
  · exact slice_3_checked
  · exact slice_4_checked
  · exact slice_5_checked
  · exact slice_6_checked
  · exact slice_7_checked

/-- A prime in the upper extension is listed or has a checked small
divisor of its normalized eleven seed. -/
theorem eleven_half_index_cases_through_62317 {t : ℕ} (ht : t.Prime)
    (hLo : 61390 ≤ t) (hHi : t ≤ 62317) :
    t ∈ elevenHalfTailSurvivors62317 ∨
      ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122 := by
  have hNewLo : 61391 ≤ t := by
    obtain ⟨k, hk⟩ := ht.odd_of_ne_two (by omega)
    omega
  let j := (t - 61391) / 128
  have hj : j < 8 := by dsimp only [j]; omega
  have hStart : 61391 + 128 * j ≤ t := by dsimp only [j]; omega
  have hEnd : t < 61391 + 128 * j + 128 := by dsimp only [j]; omega
  rcases index_slice_cases_of_checked_for (checked_slice hj) (by omega)
      ht hStart hEnd (by omega) (by omega) with hKeep | hWitness
  · exact Or.inl hKeep
  · obtain ⟨d, hd⟩ := hWitness
    have hPow : 2 * t < (2 : ℕ) ^ 17 := by change 2 * t < 131072; omega
    exact Or.inr ⟨d, eleven_witness_dvd_of_check_for hPow hd⟩

#print axioms eleven_half_index_cases_through_62317

end OMA.Erdos1052Z11ElevenHalfIndex62317Tail
