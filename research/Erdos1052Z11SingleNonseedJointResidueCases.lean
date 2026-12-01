import Erdos1052Z11SingleNonseedJointResidueFirstIndices
import Erdos1052Z11SingleNonseedJointResidueJoint00
import Erdos1052Z11SingleNonseedJointResidueJoint01
import Erdos1052Z11SingleNonseedJointResidueJoint02

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (elevenSurvivors61390)

set_option exponentiation.threshold 10000
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

private theorem eleven_power_checks_first_nine :
    elevenPowerResidueCheck (elevenExponents.take 9) = true := by
  decide +kernel

/-- The binary successor cutoff for a unique nonseed in the first window. -/
theorem single_nonseed_eleven_binary_residue_below_3200 {e : ℕ}
    (heLo : 2894 ≤ e) (heHi : e < 3200) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390) :
    SingleNonseedTerminalResidue (singleNonseedElevenSeed e) (2 ^ singleNonseedBinaryCutoff e) :=
  of_decide_eq_true (List.all_eq_true.mp eleven_power_checks_first_nine e
    (eleven_exponent_mem_first_nine heLo heHi he4 ht))

theorem single_nonseed_binary_cutoff_le_below_3200 {e : ℕ}
    (heLo : 2894 ≤ e) (heHi : e < 3200) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390) : singleNonseedBinaryCutoff e ≤ 5523 := by
  have hChecked : ((elevenExponents.take 9).all fun u =>
      decide (singleNonseedBinaryCutoff u ≤ 5523)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hChecked e
    (eleven_exponent_mem_first_nine heLo heHi he4 ht))

private theorem sophie_residue_checks_first_range :
    sophieResidueCheck (sophieBinaryIndices.take 63) = true := by
  decide +kernel

/-- Both Sophie factors exclude a carry into the next power of eleven. -/
theorem single_nonseed_sophie_residues_below_3200 {s : ℕ}
    (hsPrime : s.Prime) (hsLo : 2503 ≤ s) (hsHi : s ≤ 3465) (hsMod : s % 8 = 1 ∨ s % 8 = 3) :
    SingleNonseedSophieResidues s :=
  of_decide_eq_true (List.all_eq_true.mp sophie_residue_checks_first_range s
    (sophie_index_mem_first_range hsPrime hsLo hsHi hsMod))

private theorem joint_residue_checks_first_nine :
    jointResidueCheck (elevenExponents.take 9) = true :=
  all_of_adjacent_slices (start := 0) (n := 3) (m := 6) joint_residue_slice_00
    (all_of_adjacent_slices (start := 3) (n := 3) (m := 3) joint_residue_slice_01 joint_residue_slice_02)

/-- The joint modulus rules out an eleven seed divisor at the end of the successor chain. -/
theorem single_nonseed_joint_residue_below_3200 {e s : ℕ}
    (heLo : 2894 ≤ e) (heHi : e < 3200) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390)
    (hsPrime : s.Prime) (hsLo : 2503 ≤ s) (hsMod : s % 8 = 1 ∨ s % 8 = 3)
    (hmHi : 2 * s ≤ 1408 + (singleNonseedBinaryCutoff e - 1)) :
    SingleNonseedTerminalResidue (singleNonseedElevenSeed e) (singleNonseedJointModulus e s) := by
  have hCap := single_nonseed_binary_cutoff_le_below_3200 heLo heHi he4 ht
  have hsHi : s ≤ 3465 := by omega
  have hsMem := List.mem_of_mem_take (sophie_index_mem_first_range hsPrime hsLo hsHi hsMod)
  exact joint_residue_of_check joint_residue_checks_first_nine
    (eleven_exponent_mem_first_nine heLo heHi he4 ht) hsMem hmHi

#print axioms single_nonseed_eleven_binary_residue_below_3200
#print axioms single_nonseed_binary_cutoff_le_below_3200
#print axioms single_nonseed_sophie_residues_below_3200
#print axioms single_nonseed_joint_residue_below_3200

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
