import Erdos1052Z11NineSingleElevenExtraPeriodicRows
import Erdos1052Z11NearSingleElevenDirectOverlap

namespace OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountSupport

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenIndexAllowed)
open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows (elevenExtraIndexPass)

set_option Elab.async false

/-- The test defining the existing direct-divisor overlap. -/
def singleOverlapTest (row : ℕ × ℕ) : Bool := singleElevenIndexAllowed row.1

/-- Filter a certified divisor block by the existing test and then by the new classes. -/
def extraOverlapCount {lo hi count : ℕ} (base : ℕ × ℕ → Bool)
    (block : DivisorBlock lo hi count) : ℕ :=
  ((block.rows.filter base).filter (elevenExtraIndexPass ∘ Prod.fst)).length

private theorem extra_overlap_append {lo mid hi m n : ℕ} (base : ℕ × ℕ → Bool)
    (left : DivisorBlock lo mid m) (right : DivisorBlock mid hi n)
    (hLeft : lo ≤ mid) (hRight : mid ≤ hi) :
    extraOverlapCount base (left.append right hLeft hRight) =
      extraOverlapCount base left + extraOverlapCount base right := by
  simp only [extraOverlapCount, DivisorBlock.append, List.filter_append, List.length_append]

theorem join_extra_overlap_counts {lo mid hi m n leftCount rightCount total : ℕ}
    {base : ℕ × ℕ → Bool} {left : DivisorBlock lo mid m} {right : DivisorBlock mid hi n}
    {parent : DivisorBlock lo hi (m + n)}
    (hLeft : lo ≤ mid) (hRight : mid ≤ hi) (hParent : parent = left.append right hLeft hRight)
    (hLeftCount : extraOverlapCount base left = leftCount)
    (hRightCount : extraOverlapCount base right = rightCount)
    (hTotal : leftCount + rightCount = total) :
    extraOverlapCount base parent = total :=
  (congrArg (extraOverlapCount base) hParent).trans
    ((extra_overlap_append base left right hLeft hRight).trans
      ((congrArg₂ Nat.add hLeftCount hRightCount).trans hTotal))

theorem extra_overlap_count_of_indices_eq {lo hi count total : ℕ} (indices : List ℕ)
    (base : ℕ × ℕ → Bool) (block : DivisorBlock lo hi count)
    (hIndices : indices = (block.rows.filter base).map Prod.fst)
    (hCount : extraOverlapCount base block = total) :
    (indices.filter elevenExtraIndexPass).length = total := by
  have hMap := congrArg (fun xs : List ℕ => (xs.filter elevenExtraIndexPass).length) hIndices
  exact hMap.trans (by
    simpa only [List.filter_map, List.length_map, extraOverlapCount] using hCount)

end OMA.Erdos1052Z11NineSingleElevenExtraOverlapCountSupport
