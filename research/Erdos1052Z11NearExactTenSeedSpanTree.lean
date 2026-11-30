import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

structure SeedWindowSpan where
  lo : ℕ
  hi : ℕ
  coreIndex : ℕ
  earlyIndex : ℕ

inductive SeedSpanTree where
  | empty
  | node (span : SeedWindowSpan) (left right : SeedSpanTree)

def SeedSpanTree.find (tree : SeedSpanTree) (lo hi : ℕ) : Option SeedWindowSpan :=
  match tree with
  | .empty => none
  | .node span left right =>
      if lo < span.lo then left.find lo hi
      else if hi ≤ span.hi then some span
      else right.find lo hi

def SeedSpanTree.all (tree : SeedSpanTree) (check : SeedWindowSpan → Bool) : Bool :=
  match tree with
  | .empty => true
  | .node span left right => check span && (left.all check && right.all check)

theorem SeedSpanTree.find_checked {tree : SeedSpanTree} {check : SeedWindowSpan → Bool}
    {lo hi : ℕ} {span : SeedWindowSpan} (hAll : tree.all check = true)
    (hFind : tree.find lo hi = some span) :
    span.lo ≤ lo ∧ hi ≤ span.hi ∧ check span = true := by
  induction tree with
  | empty => contradiction
  | node atNode left right ihL ihR =>
    have ⟨hAt,hLeft,hRight⟩ : check atNode = true ∧ left.all check = true ∧ right.all check = true :=
      by simpa only [SeedSpanTree.all,Bool.and_eq_true] using hAll
    simp only [SeedSpanTree.find] at hFind
    split at hFind
    · exact ihL hLeft hFind
    next hLo =>
      split at hFind
      next hHi =>
        obtain rfl := Option.some.inj hFind
        exact ⟨Nat.le_of_not_gt hLo,hHi,hAt⟩
      · exact ihR hRight hFind

end OMA.Erdos1052Z11NearExactTenSeedTraversal
