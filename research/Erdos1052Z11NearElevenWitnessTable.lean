import Erdos1052Z11NearElevenWitnessRows000
import Erdos1052Z11NearElevenWitnessRows001
import Erdos1052Z11NearElevenWitnessRows002
import Erdos1052Z11NearElevenWitnessRows003
import Erdos1052Z11NearElevenWitnessRows004
import Erdos1052Z11NearElevenWitnessRows005
import Erdos1052Z11NearElevenWitnessRows006
import Erdos1052Z11NearElevenWitnessRows007
import Erdos1052Z11NearElevenWitnessRows008
import Erdos1052Z11NearElevenWitnessRows009
import Erdos1052Z11NearElevenWitnessRows010
import Erdos1052Z11NearElevenWitnessRows011
import Erdos1052Z11NearElevenWitnessRows012
import Erdos1052Z11NearElevenWitnessRows013
import Erdos1052Z11NearElevenWitnessRows014
import Erdos1052Z11NearElevenWitnessRows015
import Erdos1052Z11NearElevenWitnessRows016
import Erdos1052Z11NearElevenWitnessRows017
import Erdos1052Z11NearElevenWitnessRows018
import Erdos1052Z11NearElevenWitnessRows019
import Erdos1052Z11NearElevenWitnessRows020
import Erdos1052Z11NearElevenWitnessRows021
import Erdos1052Z11NearElevenWitnessRows022
import Erdos1052Z11NearElevenWitnessRows023
import Erdos1052Z11NearElevenWitnessRows024
import Erdos1052Z11NearElevenWitnessRows025
import Erdos1052Z11NearElevenWitnessRows026
import Erdos1052Z11NearElevenWitnessRows027
import Erdos1052Z11NearElevenWitnessRows028
import Erdos1052Z11NearElevenWitnessRows029
import Erdos1052Z11NearElevenWitnessRows030
import Erdos1052Z11NearElevenWitnessRows031
import Erdos1052Z11NearElevenWitnessRows032
import Erdos1052Z11NearElevenWitnessRows033
import Erdos1052Z11NearElevenWitnessRows034
import Erdos1052Z11NearElevenWitnessRows035
import Erdos1052Z11NearElevenWitnessRows036
import Erdos1052Z11NearElevenWitnessRows037
import Erdos1052Z11NearElevenWitnessRows038
import Erdos1052Z11NearElevenWitnessRows039
import Erdos1052Z11NearElevenWitnessRows040
import Erdos1052Z11NearElevenWitnessRows041
import Erdos1052Z11NearElevenWitnessRows042
import Erdos1052Z11NearElevenWitnessRows043
import Erdos1052Z11NearElevenWitnessRows044
import Erdos1052Z11NearElevenWitnessRows045
import Erdos1052Z11NearElevenWitnessRows046
import Erdos1052Z11NearElevenWitnessRows047
import Erdos1052Z11NearElevenWitnessRows048
import Erdos1052Z11NearElevenWitnessRows049
import Erdos1052Z11NearElevenWitnessRows050
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverageData

namespace OMA.Erdos1052Z11NearElevenWitnessTable

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage (witnessTree)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def elevenWitnessBatches : List (List (ℕ × ℕ)) := [
  elevenWitnessRows000, elevenWitnessRows001, elevenWitnessRows002, elevenWitnessRows003, elevenWitnessRows004,
  elevenWitnessRows005, elevenWitnessRows006, elevenWitnessRows007, elevenWitnessRows008, elevenWitnessRows009,
  elevenWitnessRows010, elevenWitnessRows011, elevenWitnessRows012, elevenWitnessRows013, elevenWitnessRows014,
  elevenWitnessRows015, elevenWitnessRows016, elevenWitnessRows017, elevenWitnessRows018, elevenWitnessRows019,
  elevenWitnessRows020, elevenWitnessRows021, elevenWitnessRows022, elevenWitnessRows023, elevenWitnessRows024,
  elevenWitnessRows025, elevenWitnessRows026, elevenWitnessRows027, elevenWitnessRows028, elevenWitnessRows029,
  elevenWitnessRows030, elevenWitnessRows031, elevenWitnessRows032, elevenWitnessRows033, elevenWitnessRows034,
  elevenWitnessRows035, elevenWitnessRows036, elevenWitnessRows037, elevenWitnessRows038, elevenWitnessRows039,
  elevenWitnessRows040, elevenWitnessRows041, elevenWitnessRows042, elevenWitnessRows043, elevenWitnessRows044,
  elevenWitnessRows045, elevenWitnessRows046, elevenWitnessRows047, elevenWitnessRows048, elevenWitnessRows049,
  elevenWitnessRows050
]

private theorem batches_checked {xs : List (ℕ × ℕ)} (hXs : xs ∈ elevenWitnessBatches)
    {row : ℕ × ℕ} (hMem : row ∈ xs) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime := by
  simp only [elevenWitnessBatches, List.mem_cons, List.not_mem_nil, or_false] at hXs
  rcases hXs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact elevenWitnessRows000_checked hMem
  · exact elevenWitnessRows001_checked hMem
  · exact elevenWitnessRows002_checked hMem
  · exact elevenWitnessRows003_checked hMem
  · exact elevenWitnessRows004_checked hMem
  · exact elevenWitnessRows005_checked hMem
  · exact elevenWitnessRows006_checked hMem
  · exact elevenWitnessRows007_checked hMem
  · exact elevenWitnessRows008_checked hMem
  · exact elevenWitnessRows009_checked hMem
  · exact elevenWitnessRows010_checked hMem
  · exact elevenWitnessRows011_checked hMem
  · exact elevenWitnessRows012_checked hMem
  · exact elevenWitnessRows013_checked hMem
  · exact elevenWitnessRows014_checked hMem
  · exact elevenWitnessRows015_checked hMem
  · exact elevenWitnessRows016_checked hMem
  · exact elevenWitnessRows017_checked hMem
  · exact elevenWitnessRows018_checked hMem
  · exact elevenWitnessRows019_checked hMem
  · exact elevenWitnessRows020_checked hMem
  · exact elevenWitnessRows021_checked hMem
  · exact elevenWitnessRows022_checked hMem
  · exact elevenWitnessRows023_checked hMem
  · exact elevenWitnessRows024_checked hMem
  · exact elevenWitnessRows025_checked hMem
  · exact elevenWitnessRows026_checked hMem
  · exact elevenWitnessRows027_checked hMem
  · exact elevenWitnessRows028_checked hMem
  · exact elevenWitnessRows029_checked hMem
  · exact elevenWitnessRows030_checked hMem
  · exact elevenWitnessRows031_checked hMem
  · exact elevenWitnessRows032_checked hMem
  · exact elevenWitnessRows033_checked hMem
  · exact elevenWitnessRows034_checked hMem
  · exact elevenWitnessRows035_checked hMem
  · exact elevenWitnessRows036_checked hMem
  · exact elevenWitnessRows037_checked hMem
  · exact elevenWitnessRows038_checked hMem
  · exact elevenWitnessRows039_checked hMem
  · exact elevenWitnessRows040_checked hMem
  · exact elevenWitnessRows041_checked hMem
  · exact elevenWitnessRows042_checked hMem
  · exact elevenWitnessRows043_checked hMem
  · exact elevenWitnessRows044_checked hMem
  · exact elevenWitnessRows045_checked hMem
  · exact elevenWitnessRows046_checked hMem
  · exact elevenWitnessRows047_checked hMem
  · exact elevenWitnessRows048_checked hMem
  · exact elevenWitnessRows049_checked hMem
  · exact elevenWitnessRows050_checked hMem

private theorem witness_tree_values : witnessTree.toList = elevenWitnessBatches.flatten.map Prod.fst := by
  decide +kernel

/-- Each index included in the witness tree has a verified prime divisor of
its putative eleven factor's successor. -/
theorem near_eleven_successor_witness {t : ℕ} (ht : t ∈ witnessTree.toList) :
    ∃ r : ℕ, elevenSuccessorRowCheck t r = true ∧ r.Prime := by
  rw [witness_tree_values] at ht
  obtain ⟨⟨s,r⟩,hRow,hEq⟩ := List.mem_map.mp ht
  subst t
  obtain ⟨xs,hXs,hMem⟩ := List.mem_flatten.mp hRow
  exact ⟨r,batches_checked hXs hMem⟩

#print axioms near_eleven_successor_witness

end OMA.Erdos1052Z11NearElevenWitnessTable
