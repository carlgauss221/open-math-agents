import Erdos1052Z11ExteriorCore45Certificates
import Erdos1052Z11PureSuccessorsAtSupplyingPair
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SupplyingPairCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11PureSuccessorsAtSupplyingPair (finitePureCandidates)
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- The core enlarged by the unique candidate pair in which the later prime supplies the earlier. -/
def extendedCore (b : ℕ) : Finset ℕ :=
  insert 1149339649797187947661
    (insert 574669824898593973831 (coreWith2179742219647188991 b))

theorem pair_outside_core {b : ℕ} (hb : b ∈ partners) :
    574669824898593973831 ∉ coreWith2179742219647188991 b ∧
      1149339649797187947661 ∉ coreWith2179742219647188991 b := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem available_count {b : ℕ} (hb : b ∈ partners) :
    (availableCoreFactors (extendedCore b)).card = 16 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem tailDelta_lt_one : tailDelta 100000000000000000000000 23 < 1 := by
  decide +kernel

/-- The rational upper bound for the two enlarged cores is strictly below two. -/
theorem abundance_cap {b : ℕ} (hb : b ∈ partners) :
    seedRatio 382 78 * (∏ r ∈ extendedCore b, W r) *
      (B 1149339649797187947662 ^ 16 *
        ((∏ r ∈ finitePureCandidates, B r) *
          (1 / (1 - tailDelta 100000000000000000000000 23)))) < 2 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

end OMA.Erdos1052Z11SupplyingPairCaps
