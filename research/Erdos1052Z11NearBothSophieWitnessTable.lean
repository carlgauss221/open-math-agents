import Erdos1052Z11NearBothSophieWitnessRows000
import Erdos1052Z11NearBothSophieWitnessRows001
import Erdos1052Z11NearBothSophieWitnessRows002
import Erdos1052Z11NearBothSophieWitnessRows004
import Erdos1052Z11NearBothSophieWitnessRows005
import Erdos1052Z11NearBothSophieWitnessRows006
import Erdos1052Z11NearBothSophieWitnessRows007
import Erdos1052Z11NearBothSophieWitnessRows008
import Erdos1052Z11NearBothSophieWitnessRows009
import Erdos1052Z11NearBothSophieWitnessRows010
import Erdos1052Z11NearBothSophieWitnessRows011
import Erdos1052Z11NearBothSophieWitnessRows012
import Erdos1052Z11NearBothSophieWitnessRows013
import Erdos1052Z11NearBothSophieWitnessRows014
import Erdos1052Z11NearBothSophieWitnessRows015
import Erdos1052Z11NearBothSophieWitnessRows017
import Erdos1052Z11NearBothSophieWitnessRows018
import Erdos1052Z11NearBothSophieWitnessRows019
import Erdos1052Z11NearBothSophieWitnessRows020
import Erdos1052Z11NearBothSophieWitnessRows021
import Erdos1052Z11NearBothSophieWitnessRows022
import Erdos1052Z11NearBothSophieWitnessRows023
import Erdos1052Z11NearBothSophieWitnessRows025
import Erdos1052Z11NearBothSophieWitnessRows026
import Erdos1052Z11NearBothSophieWitnessRows027
import Erdos1052Z11NearBothSophieWitnessRows028
import Erdos1052Z11NearBothSophieWitnessRows029
import Erdos1052Z11NearBothSophieWitnessRows030
import Erdos1052Z11NearBothSophieWitnessRows031
import Erdos1052Z11NearBothSophieWitnessRows032
import Erdos1052Z11NearBothSophieWitnessRows033
import Erdos1052Z11NearBothSophieWitnessRows034
import Erdos1052Z11NearBothSophieWitnessRows035
import Erdos1052Z11NearBothSophieWitnessRows036
import Erdos1052Z11NearEighteenThreeBinaryCoverageData

namespace OMA.Erdos1052Z11NearBothSophieWitnessTable

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck)
open OMA.Erdos1052Z11NearEighteenThreeBinaryCoverage (pairedTree)

set_option maxRecDepth 26000
set_option maxHeartbeats 0

private def bothBatches : List (List (ℕ × Bool × ℕ × ℕ)) := [
  bothSophieRows000, bothSophieRows001, bothSophieRows002, bothSophieRows004,
  bothSophieRows005, bothSophieRows006, bothSophieRows007, bothSophieRows008,
  bothSophieRows009, bothSophieRows010, bothSophieRows011, bothSophieRows012,
  bothSophieRows013, bothSophieRows014, bothSophieRows015, bothSophieRows017,
  bothSophieRows018, bothSophieRows019, bothSophieRows020, bothSophieRows021,
  bothSophieRows022, bothSophieRows023, bothSophieRows025, bothSophieRows026,
  bothSophieRows027, bothSophieRows028, bothSophieRows029, bothSophieRows030,
  bothSophieRows031, bothSophieRows032, bothSophieRows033, bothSophieRows034,
  bothSophieRows035, bothSophieRows036
]

private theorem rows_checked {xs : List (ℕ × Bool × ℕ × ℕ)} (hBatch : xs ∈ bothBatches)
    {s rFirst rOther : ℕ} {sign : Bool} (hMem : (s,sign,rFirst,rOther) ∈ xs) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true := by
  simp only [bothBatches, List.mem_cons, List.not_mem_nil, or_false] at hBatch
  rcases hBatch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact bothSophieRows000_checked hMem
  · exact bothSophieRows001_checked hMem
  · exact bothSophieRows002_checked hMem
  · exact bothSophieRows004_checked hMem
  · exact bothSophieRows005_checked hMem
  · exact bothSophieRows006_checked hMem
  · exact bothSophieRows007_checked hMem
  · exact bothSophieRows008_checked hMem
  · exact bothSophieRows009_checked hMem
  · exact bothSophieRows010_checked hMem
  · exact bothSophieRows011_checked hMem
  · exact bothSophieRows012_checked hMem
  · exact bothSophieRows013_checked hMem
  · exact bothSophieRows014_checked hMem
  · exact bothSophieRows015_checked hMem
  · exact bothSophieRows017_checked hMem
  · exact bothSophieRows018_checked hMem
  · exact bothSophieRows019_checked hMem
  · exact bothSophieRows020_checked hMem
  · exact bothSophieRows021_checked hMem
  · exact bothSophieRows022_checked hMem
  · exact bothSophieRows023_checked hMem
  · exact bothSophieRows025_checked hMem
  · exact bothSophieRows026_checked hMem
  · exact bothSophieRows027_checked hMem
  · exact bothSophieRows028_checked hMem
  · exact bothSophieRows029_checked hMem
  · exact bothSophieRows030_checked hMem
  · exact bothSophieRows031_checked hMem
  · exact bothSophieRows032_checked hMem
  · exact bothSophieRows033_checked hMem
  · exact bothSophieRows034_checked hMem
  · exact bothSophieRows035_checked hMem
  · exact bothSophieRows036_checked hMem

private theorem paired_tree_values : pairedTree.toList = bothBatches.flatten.map Prod.fst := by
  decide +kernel

theorem near_both_witnesses_of_paired_mem {s : ℕ} (hs : s ∈ pairedTree.toList) :
    ∃ rp rm : ℕ, sophieSuccessorRowCheck s true rp = true ∧ sophieSuccessorRowCheck s false rm = true := by
  rw [paired_tree_values] at hs
  obtain ⟨⟨t,sign,rFirst,rOther⟩,hRow,hEq⟩ := List.mem_map.mp hs
  subst s
  obtain ⟨xs,hXs,hMem⟩ := List.mem_flatten.mp hRow
  exact rows_checked hXs hMem

#print axioms near_both_witnesses_of_paired_mem

end OMA.Erdos1052Z11NearBothSophieWitnessTable
