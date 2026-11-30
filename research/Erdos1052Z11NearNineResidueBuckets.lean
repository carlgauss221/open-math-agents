import Erdos1052Z11NearNineResidueCoveragePart01
import Erdos1052Z11NearNineResidueCoveragePart02
import Erdos1052Z11NearNineResidueCoveragePart03
import Erdos1052Z11NearNineResidueCoveragePart04
import Erdos1052Z11NearNineResidueCoveragePart05
import Erdos1052Z11NearNineResidueCoveragePart06
import Erdos1052Z11NearNineResidueCoveragePart07
import Erdos1052Z11NearNineResidueCoveragePart08

namespace OMA.Erdos1052Z11NearNineResidueBuckets

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData
  (nearNinePrimeTree nearNinePrimeList near_nine_prime_tree_valid)

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

private theorem cover_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : nearNineBucketCoverCheck left.toList = true)
    (hRight : nearNineBucketCoverCheck right.toList = true) :
    nearNineBucketCoverCheck (CoreTree.branch size pivot left right).toList = true := by
  unfold nearNineBucketCoverCheck at hLeft hRight ⊢
  simp only [CoreTree.toList, List.all_append, hLeft, hRight, Bool.true_and]

private theorem near_nine_covered : nearNineBucketCoverCheck nearNinePrimeList = true := by
  unfold nearNinePrimeList nearNinePrimeTree
  exact cover_branch
    (cover_branch
      (cover_branch near_nine_covered_part_1 near_nine_covered_part_2)
      (cover_branch near_nine_covered_part_3 near_nine_covered_part_4))
    (cover_branch
      (cover_branch near_nine_covered_part_5 near_nine_covered_part_6)
      (cover_branch near_nine_covered_part_7 near_nine_covered_part_8))

/-- Every catalogue entry occurs in the bucket indexed by its residue. -/
theorem near_nine_prime_mem_bucket {d : ℕ} (hd : d ∈ nearNinePrimeList) :
    d ∈ nearNineResidueBucket (d % 5114) := by
  have hTop := ((CoreTree.valid_spec near_nine_prime_tree_valid).2.2 d hd).2
  exact near_nine_mem_bucket_of_check near_nine_covered hd
    (Nat.lt_trans hTop (by decide +kernel : 5 * 10 ^ 37 + 15 < (10 : ℕ) ^ 38))

#print axioms near_nine_prime_mem_bucket

end OMA.Erdos1052Z11NearNineResidueBuckets
