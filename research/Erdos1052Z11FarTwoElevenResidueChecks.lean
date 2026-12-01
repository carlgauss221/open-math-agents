import Erdos1052Z11ElevenHalfIndicesThrough20358Data

namespace OMA.Erdos1052Z11FarTwoElevenResidueChecks

open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358 (elevenHalvesThrough20358)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 20000

/-- The retained half-indices in the two-factor exponent window. -/
def farTwoElevenResidueIndices : List ℕ :=
  elevenHalvesThrough20358.filter fun t => decide (5442 ≤ 2 * t ∧ 2 * t ≤ 17053)

private def elevenResidueCheck (t : ℕ) : Bool :=
  decide ((2 : ℕ) ^ 18348 ≤ 2 ^ 18824 - (1 + 11 ^ (2 * t)) % 2 ^ 18824)

private def residueBlocks : List (List ℕ) :=
  ([0, 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240] : List ℕ).map
    fun i => (farTwoElevenResidueIndices.drop i).take 16

private theorem residue_blocks_complete : residueBlocks.flatten = farTwoElevenResidueIndices := by
  decide +kernel

private theorem residue_blocks_checked : residueBlocks.all (fun ts => ts.all elevenResidueCheck) = true := by
  simp only [residueBlocks, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  repeat' apply And.intro
  all_goals decide +kernel

theorem far_two_eleven_residue_index_count : farTwoElevenResidueIndices.length = 254 := by
  decide +kernel

/-- Every retained index has a residue gap larger than the direct correction. -/
theorem far_two_eleven_residue_gap {t : ℕ} (ht : t ∈ elevenHalvesThrough20358)
    (hLo : 5442 ≤ 2 * t) (hHi : 2 * t ≤ 17053) :
    (2 : ℕ) ^ 18348 ≤ 2 ^ 18824 - (1 + 11 ^ (2 * t)) % 2 ^ 18824 := by
  have hMem : t ∈ farTwoElevenResidueIndices :=
    List.mem_filter.mpr ⟨ht, decide_eq_true ⟨hLo, hHi⟩⟩
  have hAll : farTwoElevenResidueIndices.all elevenResidueCheck = true := by
    rw [← residue_blocks_complete, List.all_flatten]
    exact residue_blocks_checked
  exact of_decide_eq_true (List.all_eq_true.mp hAll t hMem)

theorem far_two_eleven_residue_gap_of_exponent {e : ℕ}
    (ht : e / 2 ∈ elevenHalvesThrough20358) (he4 : e % 4 = 2)
    (heLo : 5442 ≤ e) (heHi : e ≤ 17053) :
    (2 : ℕ) ^ 18348 ≤ 2 ^ 18824 - (1 + 11 ^ e) % 2 ^ 18824 := by
  have heEq : 2 * (e / 2) = e := by omega
  simpa only [heEq] using far_two_eleven_residue_gap ht (heEq.symm ▸ heLo) (heEq.symm ▸ heHi)

#print axioms far_two_eleven_residue_index_count
#print axioms far_two_eleven_residue_gap_of_exponent

end OMA.Erdos1052Z11FarTwoElevenResidueChecks
