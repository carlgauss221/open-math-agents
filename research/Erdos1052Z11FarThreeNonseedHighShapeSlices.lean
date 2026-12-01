import Erdos1052Z11FarThreeNonseedHighShapeTraversal

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeSlices

open OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal
  (coreChecksWithFree catalogChecksWithFree core_checks_with_free_append catalog_checks_with_free_append)

theorem core_checks_join_slices {free xs : List ℕ} {start n k : ℕ}
    (hFirst : coreChecksWithFree free ((xs.drop start).take n) = true)
    (hSecond : coreChecksWithFree free ((xs.drop (start + n)).take k) = true) :
    coreChecksWithFree free ((xs.drop start).take (n + k)) = true := by
  rw [List.take_add, List.drop_drop]
  exact core_checks_with_free_append hFirst hSecond

theorem catalog_checks_join_slices {free xs : List ℕ} {start n k : ℕ}
    (hFirst : catalogChecksWithFree free ((xs.drop start).take n) = true)
    (hSecond : catalogChecksWithFree free ((xs.drop (start + n)).take k) = true) :
    catalogChecksWithFree free ((xs.drop start).take (n + k)) = true := by
  rw [List.take_add, List.drop_drop]
  exact catalog_checks_with_free_append hFirst hSecond

end OMA.Erdos1052Z11FarThreeNonseedHighShapeSlices
