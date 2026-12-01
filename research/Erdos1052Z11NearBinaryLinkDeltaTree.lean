import Erdos1052Z11NearBinaryLinkDeltaKernel

namespace OMA.Erdos1052Z11NearBinaryLinkDelta

open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkParts)

theorem bounded_link_parts_check_of_contains {cap d : Nat} {test : Nat → Bool} {tree : NearLinkParts}
    (hCheck : boundedLinkPartsCheck cap test tree = true) (hd : tree.contains d = true)
    (hCap : d ≤ cap) : test d = true := by
  induction tree with
  | leaf values =>
    have hMem := List.contains_iff_mem.mp hd
    have hLeaf := List.all_eq_true.mp hCheck d hMem
    simpa only [if_pos hCap] using hLeaf
  | branch pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    by_cases hLt : d < pivot
    · exact ihLeft hLeft (by simpa only [NearLinkParts.contains, if_pos hLt] using hd)
    · have hBound : ¬ cap < pivot := Nat.not_lt.mpr (Nat.le_trans (Nat.not_lt.mp hLt) hCap)
      rw [if_neg hBound] at hRight
      exact ihRight hRight (by simpa only [NearLinkParts.contains, if_neg hLt] using hd)

theorem binary_link_delta_join {b pivot : Nat} {left right : NearLinkParts}
    (hLeft : binaryLinkDeltaPartsCheck b left = true)
    (hRight : binaryLinkDeltaPartsCheck b right = true) :
    binaryLinkDeltaPartsCheck b (.branch pivot left right) = true := by
  unfold binaryLinkDeltaPartsCheck at *
  simp only [boundedLinkPartsCheck, hLeft, hRight, ite_self, Bool.and_self]

theorem binary_link_delta_join_left {b pivot : Nat} {left right : NearLinkParts}
    (hSkip : binaryLinkDeltaOddPartCap < pivot)
    (hLeft : binaryLinkDeltaPartsCheck b left = true) :
    binaryLinkDeltaPartsCheck b (.branch pivot left right) = true := by
  unfold binaryLinkDeltaPartsCheck at *
  simp only [boundedLinkPartsCheck, hLeft, if_pos hSkip, Bool.and_self]

end OMA.Erdos1052Z11NearBinaryLinkDelta
