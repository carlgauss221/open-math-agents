import Erdos1052Z11NearPrefixRankData488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

abbrev ScoredRow488 := ℕ × ℕ × ℕ

/-- Safe bounds for the candidate values and scores of one subtree. -/
structure PrefixBox488 where
  low : ℕ
  high : ℕ
  score : ℕ

inductive PrefixScoreTree488
  | leaf (box : PrefixBox488) (rows : List ScoredRow488)
  | branch (box : PrefixBox488) (left right : PrefixScoreTree488)

def PrefixScoreTree488.box : PrefixScoreTree488 → PrefixBox488
  | .leaf box _ | .branch box _ _ => box

def PrefixScoreTree488.rows : PrefixScoreTree488 → List ScoredRow488
  | .leaf _ rows => rows
  | .branch _ left right => left.rows ++ right.rows

def PrefixBox488.bounds (box : PrefixBox488) (row : ScoredRow488) : Prop :=
  box.low ≤ row.1 ∧ row.1 ≤ box.high ∧ row.2.2 ≤ box.score

instance (box : PrefixBox488) (row : ScoredRow488) : Decidable (box.bounds row) := by
  unfold PrefixBox488.bounds
  infer_instance

def PrefixBox488.covers (box inner : PrefixBox488) : Prop :=
  box.low ≤ inner.low ∧ inner.high ≤ box.high ∧ inner.score ≤ box.score

instance (box inner : PrefixBox488) : Decidable (box.covers inner) := by
  unfold PrefixBox488.covers
  infer_instance

def PrefixScoreTree488.valid : PrefixScoreTree488 → Bool
  | .leaf box rows => rows.all (fun row => decide (box.bounds row))
  | .branch box left right =>
    decide (box.covers left.box ∧ box.covers right.box) && left.valid && right.valid

private theorem bounds_of_covered_box_488 {outer inner : PrefixBox488} {r : ScoredRow488}
    (hCovers : outer.covers inner) (hBounds : inner.bounds r) : outer.bounds r :=
  ⟨Nat.le_trans hCovers.1 hBounds.1, Nat.le_trans hBounds.2.1 hCovers.2.1, Nat.le_trans hBounds.2.2 hCovers.2.2⟩

theorem prefix_score_tree_bounds_of_mem_488 {tree : PrefixScoreTree488} {r : ScoredRow488}
    (hTree : tree.valid = true) (hMem : r ∈ tree.rows) : tree.box.bounds r := by
  induction tree with
  | leaf box rows =>
    exact of_decide_eq_true (List.all_eq_true.mp hTree r hMem)
  | branch box left right ihLeft ihRight =>
    obtain ⟨hLeftPair, hRight⟩ := Bool.and_eq_true_iff.mp hTree
    obtain ⟨hBoxes, hLeft⟩ := Bool.and_eq_true_iff.mp hLeftPair
    obtain ⟨hCoverL,hCoverR⟩ : box.covers left.box ∧ box.covers right.box :=
      of_decide_eq_true hBoxes
    rcases List.mem_append.mp hMem with hMem | hMem
    · exact bounds_of_covered_box_488 hCoverL (ihLeft hLeft hMem)
    · exact bounds_of_covered_box_488 hCoverR (ihRight hRight hMem)

def PrefixScoreTree488.select (lo hi need : ℕ) (tree : PrefixScoreTree488) : List ScoredRow488 :=
  let box := tree.box
  if lo < box.high ∧ box.low + 1 ≤ hi ∧ need ≤ box.score then
    match tree with
    | .leaf _ rows => rows.filter fun row =>
      decide (lo < row.1 ∧ row.1 + 1 ≤ hi ∧ need ≤ row.2.2)
    | .branch _ left right => left.select lo hi need ++ right.select lo hi need
  else []

theorem prefix_score_mem_select_488 {lo hi need : ℕ} {tree : PrefixScoreTree488} {r : ScoredRow488}
    (hTree : tree.valid = true) (hMem : r ∈ tree.rows)
    (hLo : lo < r.1) (hHi : r.1 + 1 ≤ hi) (hWeight : need ≤ r.2.2) :
    r ∈ tree.select lo hi need := by
  have hBounds := prefix_score_tree_bounds_of_mem_488 hTree hMem
  have hGate : lo < tree.box.high ∧ tree.box.low + 1 ≤ hi ∧ need ≤ tree.box.score :=
    ⟨Nat.lt_of_lt_of_le hLo hBounds.2.1, Nat.le_trans (Nat.succ_le_succ hBounds.1) hHi,
      Nat.le_trans hWeight hBounds.2.2⟩
  induction tree with
  | leaf box rows =>
    rw [PrefixScoreTree488.select, if_pos hGate]
    exact List.mem_filter.mpr ⟨hMem, decide_eq_true ⟨hLo,hHi,hWeight⟩⟩
  | branch box left right ihLeft ihRight =>
    rw [PrefixScoreTree488.select, if_pos hGate]
    obtain ⟨hLeftPair,hRight⟩ := Bool.and_eq_true_iff.mp hTree
    have hLeft := (Bool.and_eq_true_iff.mp hLeftPair).2
    apply List.mem_append.mpr
    rcases List.mem_append.mp hMem with hMem | hMem
    · have hBounds' := prefix_score_tree_bounds_of_mem_488 hLeft hMem
      exact Or.inl (ihLeft hLeft hMem hBounds'
        ⟨Nat.lt_of_lt_of_le hLo hBounds'.2.1, Nat.le_trans (Nat.succ_le_succ hBounds'.1) hHi,
          Nat.le_trans hWeight hBounds'.2.2⟩)
    · have hBounds' := prefix_score_tree_bounds_of_mem_488 hRight hMem
      exact Or.inr (ihRight hRight hMem hBounds'
        ⟨Nat.lt_of_lt_of_le hLo hBounds'.2.1, Nat.le_trans (Nat.succ_le_succ hBounds'.1) hHi,
          Nat.le_trans hWeight hBounds'.2.2⟩)

#print axioms prefix_score_mem_select_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
