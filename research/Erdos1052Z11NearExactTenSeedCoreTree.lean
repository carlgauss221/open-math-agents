import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NearExactTenSeedCore

def coreFloor : ℕ := 41 * 10 ^ 18

def coreUpper : ℕ := 17 * 10 ^ 28 + 3 * 10 ^ 19

/-- A sorted catalog with logarithmic access to an index and a candidate. -/
inductive CoreTree where
  | leaf (values : List ℕ)
  | branch (size pivot : ℕ) (left right : CoreTree)

namespace CoreTree

def size : CoreTree → ℕ
  | .leaf values => values.length
  | .branch n _ _ _ => n

def toList : CoreTree → List ℕ
  | .leaf values => values
  | .branch _ _ left right => left.toList ++ right.toList

def atIndex : CoreTree → ℕ → Option ℕ
  | .leaf values, i => values[i]?
  | .branch _ _ left right, i =>
      if i < left.size then left.atIndex i else right.atIndex (i - left.size)

def contains : CoreTree → ℕ → Bool
  | .leaf values, x => values.contains x
  | .branch _ pivot left right, x =>
      if x < pivot then left.contains x else right.contains x

private def listValid (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (lo ≤ x ∧ x < hi) && listValid (x + 1) hi xs

/-- Verify strict ordering, node sizes and the admissible numeric range. -/
def valid : CoreTree → ℕ → ℕ → Bool
  | .leaf values, lo, hi => listValid lo hi values
  | .branch n pivot left right, lo, hi =>
      decide (n = left.size + right.size ∧ lo ≤ pivot ∧ pivot ≤ hi) &&
        (left.valid lo pivot && right.valid pivot hi)

private theorem list_valid_spec {xs : List ℕ} {lo hi : ℕ}
    (h : listValid lo hi xs = true) :
    xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, lo ≤ x ∧ x < hi := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    simp only [listValid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hLo, hHi⟩, hTail⟩ := h
    obtain ⟨hOrd, hRange⟩ := ih hTail
    constructor
    · exact List.pairwise_cons.mpr ⟨fun y hy => (hRange y hy).1, hOrd⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hLo, hHi⟩
      · exact ⟨Nat.le_trans hLo (Nat.le_trans (Nat.le_succ x) (hRange y hy).1), (hRange y hy).2⟩

theorem valid_spec {tree : CoreTree} {lo hi : ℕ} (h : tree.valid lo hi = true) :
    tree.toList.length = tree.size ∧ tree.toList.Pairwise (· < ·) ∧
      ∀ x ∈ tree.toList, lo ≤ x ∧ x < hi := by
  induction tree generalizing lo hi with
  | leaf xs =>
    exact ⟨rfl, list_valid_spec h⟩
  | branch n pivot left right ihLeft ihRight =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hSize, hLower, hUpper⟩, hLeft, hRight⟩ := h
    obtain ⟨hLenL, hOrdL, hRangeL⟩ := ihLeft hLeft
    obtain ⟨hLenR, hOrdR, hRangeR⟩ := ihRight hRight
    refine ⟨?_, List.pairwise_append.mpr ⟨hOrdL, hOrdR, ?_⟩, ?_⟩
    · simp only [toList, size, List.length_append, hLenL, hLenR, hSize]
    · intro x hx y hy
      exact Nat.lt_of_lt_of_le (hRangeL x hx).2 (hRangeR y hy).1
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxR
      · exact ⟨(hRangeL x hxL).1, Nat.lt_of_lt_of_le (hRangeL x hxL).2 hUpper⟩
      · exact ⟨Nat.le_trans hLower (hRangeR x hxR).1, (hRangeR x hxR).2⟩

theorem at_index_eq_get {tree : CoreTree} {lo hi : ℕ}
    (h : tree.valid lo hi = true) (i : ℕ) : tree.atIndex i = tree.toList[i]? := by
  induction tree generalizing lo hi i with
  | leaf xs => rfl
  | branch n pivot left right ihLeft ihRight =>
    simp only [valid, Bool.and_eq_true] at h
    have hLen := (valid_spec h.2.1).1
    simp only [atIndex, toList, List.getElem?_append, hLen, ihLeft h.2.1, ihRight h.2.2]

theorem mem_of_contains {tree : CoreTree} {x : ℕ} (h : tree.contains x = true) :
    x ∈ tree.toList := by
  induction tree with
  | leaf xs => exact List.contains_iff_mem.mp h
  | branch _ pivot left right ihLeft ihRight =>
    simp only [contains] at h
    split at h
    · exact List.mem_append_left _ (ihLeft h)
    · exact List.mem_append_right _ (ihRight h)

/-- The endpoints enclose no value if they lie between two consecutive entries. -/
def gapOK (tree : CoreTree) (i lo hi : ℕ) : Bool :=
  decide (i ≤ tree.size ∧
    (if i = 0 then 0 else (tree.atIndex (i - 1)).getD 0) ≤ lo ∧
    hi < (tree.atIndex i).getD coreUpper)

theorem gap_excludes {tree : CoreTree} {a b i lo hi x : ℕ}
    (hValid : tree.valid a b = true) (hGap : tree.gapOK i lo hi = true)
    (hx : x ∈ tree.toList) (hlo : lo < x) : hi < x := by
  obtain ⟨hLength, hSorted, _⟩ := valid_spec hValid
  have hOrder := List.pairwise_iff_getElem.mp hSorted
  unfold gapOK at hGap
  obtain ⟨hILen, hLower, hUpper⟩ := of_decide_eq_true hGap
  obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hx
  rw [← hLength] at hILen
  by_cases hBefore : k < i
  · have hINe : i ≠ 0 := by omega
    have hPrev : i - 1 < tree.toList.length := by omega
    have hLe : tree.toList[k] ≤ tree.toList[i-1] := by
      rcases Nat.lt_or_eq_of_le (show k ≤ i - 1 by omega) with hLt | hEq
      · exact Nat.le_of_lt (hOrder k (i - 1) hk hPrev hLt)
      · subst k
        exact Nat.le_refl _
    rw [if_neg hINe, at_index_eq_get hValid,
      List.getElem?_eq_getElem hPrev, Option.getD_some] at hLower
    rw [hAt] at hLe
    exact ((Nat.not_le_of_gt hlo) (Nat.le_trans hLe hLower)).elim
  · have hLe : i ≤ k := Nat.le_of_not_gt hBefore
    have hiIndex : i < tree.toList.length := Nat.lt_of_le_of_lt hLe hk
    have hNext : tree.toList[i] ≤ tree.toList[k] := by
      rcases Nat.lt_or_eq_of_le hLe with hLt | hEq
      · exact Nat.le_of_lt (hOrder i k hiIndex hk hLt)
      · subst i
        exact Nat.le_refl _
    rw [at_index_eq_get hValid, List.getElem?_eq_getElem hiIndex, Option.getD_some] at hUpper
    rw [hAt] at hNext
    exact Nat.lt_of_lt_of_le hUpper hNext

end CoreTree
end OMA.Erdos1052Z11NearExactTenSeedCore
