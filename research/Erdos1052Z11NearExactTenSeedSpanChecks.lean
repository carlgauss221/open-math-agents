import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11NearExactTenSeedSpanData
import Erdos1052Z11NearExactTenSeedCoreData
import Erdos1052Z11NearExactTenEarlySourceTrees

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11NearExactTenSeedCore (nearSeedCoreGapOK)
open OMA.Erdos1052Z11NearExactTenEarlySourceGaps (nearSeedEarlyGapOK)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 31000
set_option maxHeartbeats 0

/-- Each span fits in a certified gap of both of the catalogs. -/
def seedSpanCheck (b c : ℕ) (span : SeedWindowSpan) : Bool :=
  nearSeedCoreGapOK b c span.coreIndex span.lo span.hi &&
    nearSeedEarlyGapOK b c span.earlyIndex span.lo span.hi

theorem seed_span_checks {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (seedSpanTree b c).all (seedSpanCheck b c) = true := by
  simp only [partners,closePrimes,Finset.mem_insert,Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

#print axioms seed_span_checks

end OMA.Erdos1052Z11NearExactTenSeedTraversal
