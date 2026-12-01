import Erdos1052Z11NearHeavyPrefixHeadsAt2446Data
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

open private nearHighHeadProfile from Erdos1052Z11NearHeavyPrefixHeadsAt2446Data

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Count the stored fourth-prime entries over all first, second, and third primes. -/
def nearHighHeadRowCount (b c : ℕ) : ℕ :=
  ((nearHighHeadProfile b c).2.map fun group =>
    (group.2.map fun row => row.2.2.length).sum).sum

theorem near_high_head_row_counts :
    nearHighHeadRowCount 57541523965341613 25364273089539473407 = 11915 ∧
    nearHighHeadRowCount 57541523965341613 40509232342592651263 = 8840 ∧
    nearHighHeadRowCount 57541523968855453 25364273089539473407 = 9731 ∧
    nearHighHeadRowCount 57541523968855453 40509232342592651263 = 6441 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms near_high_head_row_counts

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
