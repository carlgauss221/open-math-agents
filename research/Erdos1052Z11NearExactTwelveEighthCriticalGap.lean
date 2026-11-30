import Erdos1052Z11NearExactTenSeedCoreTree

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

/-- Check an interval by following the one branch that can contain it. The
catalogue pivots are entries, so an interval containing a pivot is rejected. -/
def coreGapOK (tree : CoreTree) (lo hi : ℕ) : Bool :=
  match tree with
  | .leaf xs => xs.all fun x => decide (x ≤ lo ∨ hi < x)
  | .branch _ pivot left right =>
    if hi < pivot then coreGapOK left lo hi
    else if pivot ≤ lo then coreGapOK right lo hi
    else false

theorem core_gap_excludes {tree : CoreTree} {lo hi x a b : ℕ}
    (hValid : tree.valid a b = true) (hOK : coreGapOK tree lo hi = true)
    (hx : x ∈ tree.toList) (hLo : lo < x) : hi < x := by
  induction tree generalizing a b with
  | leaf xs =>
    exact (of_decide_eq_true (List.all_eq_true.mp hOK x hx)).resolve_left (Nat.not_le_of_gt hLo)
  | branch n pivot left right ihLeft ihRight =>
    simp only [CoreTree.valid, Bool.and_eq_true] at hValid
    obtain ⟨_,hLeft,hRight⟩ := hValid
    by_cases hHi : hi < pivot
    · simp only [coreGapOK, if_pos hHi] at hOK
      rcases List.mem_append.mp hx with hX | hX
      · exact ihLeft hLeft hOK hX
      · exact Nat.lt_of_lt_of_le hHi (((CoreTree.valid_spec hRight).2.2 x hX).1)
    · by_cases hPivot : pivot ≤ lo
      · simp only [coreGapOK, if_neg hHi, if_pos hPivot] at hOK
        rcases List.mem_append.mp hx with hX | hX
        · exact (Nat.not_lt_of_ge (Nat.le_trans hPivot (Nat.le_of_lt hLo))
            (((CoreTree.valid_spec hLeft).2.2 x hX).2)).elim
        · exact ihRight hRight hOK hX
      · simp [coreGapOK,hHi,hPivot] at hOK

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
