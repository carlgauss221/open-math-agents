import Erdos1052Z11NearTailSmallBinarySeedCheck2446Buckets2657
import Erdos1052Z11NearTailSmallBinarySeedCheck2446Buckets2659

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

def nearTailCheckBoth2446 : ℕ → Bool :=
  checkNearTailBase2446 nearTailBuckets2657 nearTailBuckets2659

theorem near_tail_cofactor_index_of_half2446 {t u : ℕ}
    (hHalf : t = 2657 ∨ t = 2659) (hu : u ∈ nearTailCofactors2446) :
    checkNearCofactorIndex2446 t (if t = 2657 then nearTailBuckets2657 else nearTailBuckets2659) u =
      true := by
  rcases hHalf with rfl | rfl
  · exact near_tail_cofactor_index_2657 hu
  · exact near_tail_cofactor_index_2659 hu

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
