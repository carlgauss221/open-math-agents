import Erdos1052Z11ExteriorCore45Certificates
import Erdos1052Z11ExteriorCapAfterThreeInserts
import Erdos1052Z11FinitePureTailAtLargeFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11HighSourceCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11ExteriorCapAfterThreeInserts (least_exterior_after_three_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound pure_prod_le)
open private W B from Erdos1052Z11Without240283

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6500000 in
set_option exponentiation.threshold 512 in
/-- Both cores give a strict cap at the refined high cutoff. -/
theorem high_source_cap {b : ℕ} (hb : b ∈ partners) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W 58922351164924629223 * W 62331255119565671263 * W 81018465710462545231 *
      (B 40000000000000000000000 ^ 20 * pureTailBound 40000000000000000000000) < 2 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

/-- After three primes meeting the refined lower bounds, the next prime lies below the high cutoff. -/
theorem least_exterior_lt_of_high_source_prefix {m e b p q r : ℕ} {P : Finset ℕ}
    (hP : ∀ s ∈ P, s.Prime ∧ s ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ s ∈ P, (s + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ s ∈ P, s)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hpP : p ∈ P) (hpOut : p ∉ coreWith2179742219647188991 b)
    (hqP : q ∈ P) (hqOut : q ∉ insert p (coreWith2179742219647188991 b))
    (hrP : r ∈ P) (hrOut : r ∉ insert q (insert p (coreWith2179742219647188991 b)))
    (hpFloor : 58922351164924629223 ≤ p) (hqFloor : 62331255119565671263 ≤ q)
    (hrFloor : 81018465710462545231 ≤ r) :
    ∃ s ∈ P \ insert r (insert q (insert p (coreWith2179742219647188991 b))),
      s < 40000000000000000000000 ∧
      (∀ t ∈ P \ insert r (insert q (insert p (coreWith2179742219647188991 b))), s ≤ t) ∧
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ s + 1 →
        t ∈ insert r (insert q (insert p (coreWith2179742219647188991 b)))) := by
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hCard : (availableCoreFactors (coreWith2179742219647188991 b)).card + 3 ≤ 20 := by
    rw [available_count b hb]
  exact least_exterior_after_three_insert_lt_of_pure_cap
    (L := 40000000000000000000000) hP E hCore hpP hpOut hqP hqOut hrP hrOut
    (by decide) hpFloor (by decide) hqFloor (by decide) hrFloor hCard hm he (by decide)
    (pure_prod_le (by decide)) (high_source_cap hb)

end OMA.Erdos1052Z11HighSourceCap
