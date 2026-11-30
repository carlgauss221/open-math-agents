import Erdos1052Z11NearExactTenSeedHeadCoverage

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

private theorem second_index (i : Fin (nearMinimumCandidateList 57541523968855453 40509232342592651263).length) :
    secondRowsCheck 57541523968855453 40509232342592651263 ((nearMinimumCandidateList 57541523968855453 40509232342592651263).get i) = true := by
  fin_cases i <;> decide +kernel

private theorem third_index (i : Fin (seedPairRows 57541523968855453 40509232342592651263).length) :
    thirdRowsCheck 57541523968855453 40509232342592651263 ((seedPairRows 57541523968855453 40509232342592651263).get i) = true := by
  fin_cases i <;> decide +kernel

theorem seed_second_check_secondFarther (p : ℕ) (hp : p ∈ nearMinimumCandidateList 57541523968855453 40509232342592651263) :
    secondRowsCheck 57541523968855453 40509232342592651263 p = true := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact second_index i

theorem seed_third_check_secondFarther (row : SeedPairRow) (hRow : row ∈ seedPairRows 57541523968855453 40509232342592651263) :
    thirdRowsCheck 57541523968855453 40509232342592651263 row = true := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  exact third_index i

#print axioms seed_second_check_secondFarther
#print axioms seed_third_check_secondFarther

end OMA.Erdos1052Z11NearExactTenSeedTraversal
