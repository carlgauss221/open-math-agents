import Erdos1052Z11LargeCombinedBinaryChain
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSuccessorChainAt1138

open private eleven_chain_impossible_of_residue_bounds from Erdos1052Z11LargeCombinedBinaryChain

set_option exponentiation.threshold 4500

/-- At eleven exponent 1138, the normalized seed cannot supply a two-step
successor chain of combined binary weight at least 2953. -/
theorem eleven_seed_successor_chain_impossible_1138 {y q r u v : ℕ}
    (hWeight : 2953 ≤ u + v) (hy : 0 < y) (hyDvd : y ∣ (1 + 11 ^ 1138) / 122)
    (hQPos : 0 < q) (hrOdd : Odd r) (hq : q ∣ y + 1) (hr : r ∣ q + 1)
    (hu : (2 : ℕ) ^ u ∣ q + 1) (hv : (2 : ℕ) ^ v ∣ r + 1) : False := by
  exact eleven_chain_impossible_of_residue_bounds
    (a := 980) (b := 1963) (s := 982) (t := 1972) hWeight (by decide)
    (by decide +kernel) (by decide +kernel) hy hyDvd hQPos hrOdd hq hr hu hv

#print axioms eleven_seed_successor_chain_impossible_1138

end OMA.Erdos1052Z11ElevenSuccessorChainAt1138
