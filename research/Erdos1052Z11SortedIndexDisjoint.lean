import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11SortedIndexDisjoint

set_option Elab.async false

/-- Conservatively test two increasing lists for disjointness by advancing the smaller head. -/
def checkDisjointIncreasing (fuel : Nat) (left right : List Nat) : Bool :=
  match fuel, left, right with
  | _, [], _ => true
  | _, _ :: _, [] => true
  | 0, _ :: _, _ :: _ => false
  | fuel + 1, x :: xs, y :: ys =>
    if x < y then checkDisjointIncreasing fuel xs (y :: ys)
    else if y < x then checkDisjointIncreasing fuel (x :: xs) ys
    else false
termination_by structural fuel

private theorem disjoint_cons_of_smaller {x y : ℕ} {xs ys : List ℕ}
    (hxy : x < y) (hRight : (y :: ys).Pairwise (· < ·))
    (hTail : Disjoint xs.toFinset (y :: ys).toFinset) :
    Disjoint (x :: xs).toFinset (y :: ys).toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro z hzLeft hzRight
  rcases List.mem_cons.mp (List.mem_toFinset.mp hzLeft) with rfl | hzTail
  · rcases List.mem_cons.mp (List.mem_toFinset.mp hzRight) with hHead | hRest
    · exact hxy.ne hHead
    · exact (Nat.lt_asymm hxy) ((List.pairwise_cons.mp hRight).1 _ hRest)
  · exact Finset.disjoint_left.mp hTail (List.mem_toFinset.mpr hzTail) hzRight

/-- A successful comparison certifies that the two increasing lists have no common value. -/
theorem disjoint_toFinset_of_check {fuel : Nat} {left right : List Nat}
    (hLeft : left.Pairwise (· < ·)) (hRight : right.Pairwise (· < ·))
    (hCheck : checkDisjointIncreasing fuel left right = true) :
    Disjoint left.toFinset right.toFinset := by
  induction fuel generalizing left right with
  | zero =>
    cases left with
    | nil => simp
    | cons x xs =>
      cases right with
      | nil => simp
      | cons y ys => simp [checkDisjointIncreasing] at hCheck
  | succ fuel ih =>
    cases left with
    | nil => simp
    | cons x xs =>
      cases right with
      | nil => simp
      | cons y ys =>
        by_cases hxy : x < y
        · have hCheckTail : checkDisjointIncreasing fuel xs (y :: ys) = true := by
            simpa only [checkDisjointIncreasing, hxy, if_true] using hCheck
          exact disjoint_cons_of_smaller hxy hRight
            (ih (List.pairwise_cons.mp hLeft).2 hRight hCheckTail)
        · by_cases hyx : y < x
          · have hCheckTail : checkDisjointIncreasing fuel (x :: xs) ys = true := by
              simpa only [checkDisjointIncreasing, hxy, hyx, if_false, if_true] using hCheck
            have hTail := ih hLeft (List.pairwise_cons.mp hRight).2 hCheckTail
            exact (disjoint_cons_of_smaller hyx hLeft hTail.symm).symm
          · simp [checkDisjointIncreasing, hxy, hyx] at hCheck

#print axioms disjoint_toFinset_of_check

end OMA.Erdos1052Z11SortedIndexDisjoint
