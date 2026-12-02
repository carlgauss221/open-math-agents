import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart00
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart01
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart02
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart03
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart04
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart05
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart06
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart07
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart08
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart09
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart10
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart11
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart12
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart13
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart14
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart15
import Erdos1052Z11NearOneParentPrimeSeedRowsZeroPart16

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenMultipliers)

private theorem zero_seed_row_multipliers :
    oneParentCompositeElevenMultipliers 0 =
      zeroSeedRowPart00 ++
      zeroSeedRowPart01 ++
      zeroSeedRowPart02 ++
      zeroSeedRowPart03 ++
      zeroSeedRowPart04 ++
      zeroSeedRowPart05 ++
      zeroSeedRowPart06 ++
      zeroSeedRowPart07 ++
      zeroSeedRowPart08 ++
      zeroSeedRowPart09 ++
      zeroSeedRowPart10 ++
      zeroSeedRowPart11 ++
      zeroSeedRowPart12 ++
      zeroSeedRowPart13 ++
      zeroSeedRowPart14 ++
      zeroSeedRowPart15 ++
      zeroSeedRowPart16 := by decide +kernel

/-- For power zero of eleven, all active one-parent candidates pass both seed checks. -/
theorem one_parent_prime_seed_row_zero : oneParentPrimeSeedRow 0 = true := by
  rw [oneParentPrimeSeedRow, zero_seed_row_multipliers]
  simp only [List.all_append, Bool.and_self,
    zero_seed_row_part_00_checked,
    zero_seed_row_part_01_checked,
    zero_seed_row_part_02_checked,
    zero_seed_row_part_03_checked,
    zero_seed_row_part_04_checked,
    zero_seed_row_part_05_checked,
    zero_seed_row_part_06_checked,
    zero_seed_row_part_07_checked,
    zero_seed_row_part_08_checked,
    zero_seed_row_part_09_checked,
    zero_seed_row_part_10_checked,
    zero_seed_row_part_11_checked,
    zero_seed_row_part_12_checked,
    zero_seed_row_part_13_checked,
    zero_seed_row_part_14_checked,
    zero_seed_row_part_15_checked,
    zero_seed_row_part_16_checked]

#print axioms one_parent_prime_seed_row_zero

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
