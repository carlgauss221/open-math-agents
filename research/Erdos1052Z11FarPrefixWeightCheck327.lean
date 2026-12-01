import Erdos1052Z11FarPrefixWeightCheck327FirstJoins
import Erdos1052Z11FarPrefixWeightCheck327SecondJoins

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

/-- Both far rank catalogues rule out total prefix weight at least 328. -/
theorem far_prefix_profile_checked_327 {b : ℕ} (hb : b ∈ partners) :
    farPrefixProfileCheck327 b = true := by
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl
  · exact far_prefix_first_profile_checked_327
  · exact far_prefix_second_profile_checked_327

#print axioms far_prefix_profile_checked_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
