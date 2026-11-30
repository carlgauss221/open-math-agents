import Erdos1052Z11NearExactTenSeedHeadCoverage

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

private theorem second_index (i : Fin (nearMinimumCandidateList 57541523968855453 25364273089539473407).length) :
    secondRowsCheck 57541523968855453 25364273089539473407 ((nearMinimumCandidateList 57541523968855453 25364273089539473407).get i) = true := by
  fin_cases i <;> decide +kernel

private theorem third_index (i : Fin (seedPairRows 57541523968855453 25364273089539473407).length) :
    thirdRowsCheck 57541523968855453 25364273089539473407 ((seedPairRows 57541523968855453 25364273089539473407).get i) = true := by
  fin_cases i <;> decide +kernel

theorem seed_second_check_secondNear (p : ℕ) (hp : p ∈ nearMinimumCandidateList 57541523968855453 25364273089539473407) :
    secondRowsCheck 57541523968855453 25364273089539473407 p = true := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact second_index i

theorem seed_third_check_secondNear (row : SeedPairRow) (hRow : row ∈ seedPairRows 57541523968855453 25364273089539473407) :
    thirdRowsCheck 57541523968855453 25364273089539473407 row = true := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  exact third_index i

#print axioms seed_second_check_secondNear
#print axioms seed_third_check_secondNear

end OMA.Erdos1052Z11NearExactTenSeedTraversal
