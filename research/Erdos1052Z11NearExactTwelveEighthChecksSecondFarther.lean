import Erdos1052Z11NearExactTwelveEighthHeadCoverage

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal (SeedPairRow seedPairRows)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

private theorem check_second_index (i : Fin (nearMinimumCandidateList 57541523968855453 40509232342592651263).length) :
    eighthSecondRowsCheck 57541523968855453 40509232342592651263 ((nearMinimumCandidateList 57541523968855453 40509232342592651263).get i) = true := by
  fin_cases i <;> decide +kernel

private theorem check_third_index (i : Fin (seedPairRows 57541523968855453 40509232342592651263).length) :
    eighthThirdRowsCheck 57541523968855453 40509232342592651263 ((seedPairRows 57541523968855453 40509232342592651263).get i) = true := by
  fin_cases i <;> decide +kernel

theorem eighth_second_check_secondFarther (p : ℕ) (hp : p ∈ nearMinimumCandidateList 57541523968855453 40509232342592651263) :
    eighthSecondRowsCheck 57541523968855453 40509232342592651263 p = true := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact check_second_index i

theorem eighth_third_check_secondFarther (row : SeedPairRow) (hRow : row ∈ seedPairRows 57541523968855453 40509232342592651263) :
    eighthThirdRowsCheck 57541523968855453 40509232342592651263 row = true := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  exact check_third_index i

#print axioms eighth_second_check_secondFarther
#print axioms eighth_third_check_secondFarther

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
