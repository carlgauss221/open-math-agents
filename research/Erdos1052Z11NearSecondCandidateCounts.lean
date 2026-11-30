import Erdos1052Z11NearSecondCandidates

namespace OMA.Erdos1052Z11NearSecondCandidates

open scoped BigOperators
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- Counts of compatible first and second exterior primes in the four close-prime cases. -/
theorem near_second_pair_counts :
    (∑ p ∈ nearMinimumCandidates 57541523965341613 25364273089539473407,
      (nearSecondCandidates 57541523965341613 25364273089539473407 p).card) = 692 ∧
    (∑ p ∈ nearMinimumCandidates 57541523965341613 40509232342592651263,
      (nearSecondCandidates 57541523965341613 40509232342592651263 p).card) = 653 ∧
    (∑ p ∈ nearMinimumCandidates 57541523968855453 25364273089539473407,
      (nearSecondCandidates 57541523968855453 25364273089539473407 p).card) = 553 ∧
    (∑ p ∈ nearMinimumCandidates 57541523968855453 40509232342592651263,
      (nearSecondCandidates 57541523968855453 40509232342592651263 p).card) = 543 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end OMA.Erdos1052Z11NearSecondCandidates
