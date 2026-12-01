import Erdos1052Z11SingleNonseedJointResidueCases
import Erdos1052Z11SingleNonseedJointResidueLateElevenIndices
import Erdos1052Z11SingleNonseedJointResidueLateSophieIndices
import Erdos1052Z11SingleNonseedJointResidueLateNumeric

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (elevenSurvivors61390)

set_option maxRecDepth 20000
set_option maxHeartbeats 9500000

/-- The binary successor cutoff throughout the larger exponent window. -/
theorem single_nonseed_eleven_binary_residue_below_5154 {e : ℕ}
    (heLo : 2894 ≤ e) (heHi : e < 5154) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390) :
    SingleNonseedTerminalResidue (singleNonseedElevenSeed e) (2 ^ singleNonseedBinaryCutoff e) := by
  by_cases heEarly : e < 3200
  · exact single_nonseed_eleven_binary_residue_below_3200 heLo heEarly he4 ht
  exact of_decide_eq_true (List.all_eq_true.mp eleven_power_checks_late e
    (eleven_exponent_mem_late (by omega) heHi he4 ht))

theorem single_nonseed_binary_cutoff_le_below_5154 {e : ℕ}
    (heLo : 2894 ≤ e) (heHi : e < 5154) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390) : singleNonseedBinaryCutoff e ≤ 8844 := by
  by_cases heEarly : e < 3200
  · exact (single_nonseed_binary_cutoff_le_below_3200 heLo heEarly he4 ht).trans (by decide)
  have hChecked : ((elevenExponents.drop 9).all fun u =>
      decide (singleNonseedBinaryCutoff u ≤ 8844)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hChecked e
    (eleven_exponent_mem_late (by omega) heHi he4 ht))

theorem single_nonseed_sophie_residues_below_5154 {s : ℕ}
    (hsPrime : s.Prime) (hsLo : 2503 ≤ s) (hsHi : s ≤ 5125) (hsMod : s % 8 = 1 ∨ s % 8 = 3) :
    SingleNonseedSophieResidues s := by
  by_cases hsEarly : s ≤ 3465
  · exact single_nonseed_sophie_residues_below_3200 hsPrime hsLo hsEarly hsMod
  exact of_decide_eq_true (List.all_eq_true.mp sophie_residue_checks_late s
    (sophie_index_mem_late hsPrime (by omega) hsHi hsMod))

/-- Kernel checks for the bands cover the exact joint modulus of each remaining pair. -/
theorem single_nonseed_joint_residue_below_5154 {e s : ℕ}
    (heLo : 2894 ≤ e) (heHi : e < 5154) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390)
    (hsPrime : s.Prime) (hsLo : 2503 ≤ s) (hsMod : s % 8 = 1 ∨ s % 8 = 3)
    (hmHi : 2 * s ≤ 1408 + (singleNonseedBinaryCutoff e - 1)) :
    SingleNonseedTerminalResidue (singleNonseedElevenSeed e) (singleNonseedJointModulus e s) := by
  by_cases heEarly : e < 3200
  · exact single_nonseed_joint_residue_below_3200 heLo heEarly he4 ht hsPrime hsLo hsMod hmHi
  have hCap := single_nonseed_binary_cutoff_le_below_5154 heLo heHi he4 ht
  exact joint_residue_of_band_check joint_residue_band_checks_late
    (eleven_exponent_mem_late (by omega) heHi he4 ht) hsLo (by omega) hmHi

#print axioms single_nonseed_eleven_binary_residue_below_5154
#print axioms single_nonseed_binary_cutoff_le_below_5154
#print axioms single_nonseed_sophie_residues_below_5154
#print axioms single_nonseed_joint_residue_below_5154

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
