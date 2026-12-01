import Erdos1052Z11NearExactTenSeedCoreTree

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

/-- On a valid sorted tree, search only the branches that meet the closed interval. -/
def shapeWindowEmpty (tree : CoreTree) (lo hi : ℕ) : Bool :=
  match tree with
  | .leaf xs => xs.all (fun x => decide (x < lo ∨ hi < x))
  | .branch _ pivot left right =>
    if hi < pivot then shapeWindowEmpty left lo hi
    else if lo < pivot then shapeWindowEmpty left lo hi && shapeWindowEmpty right lo hi
    else shapeWindowEmpty right lo hi

theorem shape_window_empty_sound {tree : CoreTree} {a b lo hi x : ℕ}
    (hValid : tree.valid a b = true) (hCheck : shapeWindowEmpty tree lo hi = true)
    (hMem : x ∈ tree.toList) (hLo : lo ≤ x) (hHi : x ≤ hi) : False := by
  induction tree generalizing a b with
  | leaf values =>
    have hOut := of_decide_eq_true (List.all_eq_true.mp hCheck x hMem)
    exact hOut.elim (Nat.not_lt_of_ge hLo) (Nat.not_lt_of_ge hHi)
  | branch size pivot left right ihLeft ihRight =>
    simp only [CoreTree.valid, Bool.and_eq_true] at hValid
    rcases List.mem_append.mp hMem with hLeft | hRight
    · by_cases hUpper : hi < pivot
      · exact ihLeft hValid.2.1 (by simpa only [shapeWindowEmpty, if_pos hUpper] using hCheck) hLeft
      · have hLower : lo < pivot := Nat.lt_of_le_of_lt hLo ((CoreTree.valid_spec hValid.2.1).2.2 x hLeft).2
        have h : shapeWindowEmpty left lo hi = true ∧ shapeWindowEmpty right lo hi = true := by
          simpa only [shapeWindowEmpty, if_neg hUpper, if_pos hLower, Bool.and_eq_true] using hCheck
        exact ihLeft hValid.2.1 h.1 hLeft
    · have hUpper : ¬ hi < pivot := Nat.not_lt_of_ge
        (Nat.le_trans ((CoreTree.valid_spec hValid.2.2).2.2 x hRight).1 hHi)
      by_cases hLower : lo < pivot
      · have h : shapeWindowEmpty left lo hi = true ∧ shapeWindowEmpty right lo hi = true := by
          simpa only [shapeWindowEmpty, if_neg hUpper, if_pos hLower, Bool.and_eq_true] using hCheck
        exact ihRight hValid.2.2 h.2 hRight
      · exact ihRight hValid.2.2
          (by simpa only [shapeWindowEmpty, if_neg hUpper, if_neg hLower] using hCheck) hRight

theorem shape_tree_branch_valid {n pivot lo hi : ℕ} {left right : CoreTree}
    (hSize : n = left.size + right.size) (hLo : lo ≤ pivot) (hHi : pivot ≤ hi)
    (hLeft : left.valid lo pivot = true) (hRight : right.valid pivot hi = true) :
    (CoreTree.branch n pivot left right).valid lo hi = true := by
  simp only [CoreTree.valid, decide_eq_true (And.intro hSize (And.intro hLo hHi)),
    hLeft, hRight, Bool.and_self]

end OMA.Erdos1052Z11FarTenthShapeCatalog
