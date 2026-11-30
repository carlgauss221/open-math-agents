import Erdos1052Z11NearExactTwelveEighthSourceCheckSupport

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

set_option maxRecDepth 28000
set_option maxHeartbeats 0

private theorem checked_at
    (i : Fin ((eighthSourceKeys.drop 126).take 18).length) :
    eighthSourceCheck (((eighthSourceKeys.drop 126).take 18).get i) := by
  fin_cases i <;> decide +kernel

theorem eighth_source_cache_group_07 :
    (((eighthSourceKeys.drop 126).take 18).all fun d=>decide (eighthSourceCheck d)) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hd
  exact decide_eq_true (checked_at i)

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
