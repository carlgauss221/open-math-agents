import Erdos1052Z11NearExactTwelveEighthHeadCoverage

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal (SeedPairRow seedPairRows)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

private theorem check_second_index (i : Fin (nearMinimumCandidateList 57541523968855453 25364273089539473407).length) :
    eighthSecondRowsCheck 57541523968855453 25364273089539473407 ((nearMinimumCandidateList 57541523968855453 25364273089539473407).get i) = true := by
  fin_cases i <;> decide +kernel

private theorem check_third_index (i : Fin (seedPairRows 57541523968855453 25364273089539473407).length) :
    eighthThirdRowsCheck 57541523968855453 25364273089539473407 ((seedPairRows 57541523968855453 25364273089539473407).get i) = true := by
  fin_cases i <;> decide +kernel

theorem eighth_second_check_secondNear (p : ℕ) (hp : p ∈ nearMinimumCandidateList 57541523968855453 25364273089539473407) :
    eighthSecondRowsCheck 57541523968855453 25364273089539473407 p = true := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact check_second_index i

theorem eighth_third_check_secondNear (row : SeedPairRow) (hRow : row ∈ seedPairRows 57541523968855453 25364273089539473407) :
    eighthThirdRowsCheck 57541523968855453 25364273089539473407 row = true := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  exact check_third_index i

#print axioms eighth_second_check_secondNear
#print axioms eighth_third_check_secondNear

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
