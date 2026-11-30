import Erdos1052Z11NearExactTenSeedTraversalSupport
import Erdos1052Z11NearExactTenSeventhSourceGap

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11NearExactTenSeventhSourceGap
  (seventhSeedSourceEmpty seventhSeedMixedEmpty)

def fullHeadCheck (b c : ℕ) : SeedHeadRow → Bool :=
  seedHeadCheck seventhSeedSourceEmpty seventhSeedMixedEmpty b c

/-- Combine consecutive fragments without repeating either numerical check. -/
theorem all_of_verified_slice {xs : List SeedHeadRow} {f : SeedHeadRow → Bool} {i n : ℕ}
    (hChunk : ((xs.drop i).take n).all f = true)
    (hRest : (xs.drop (i + n)).all f = true) :
    (xs.drop i).all f = true := by
  calc
    _ = (((xs.drop i).take n) ++ (xs.drop i).drop n).all f := by rw [List.take_append_drop]
    _ = true := by simp only [List.all_append,hChunk,List.drop_drop,hRest,Bool.and_self]

#print axioms all_of_verified_slice

end OMA.Erdos1052Z11NearExactTenSeedTraversal
