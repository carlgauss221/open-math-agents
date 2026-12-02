import Erdos1052Z11NineOppositePairOccupiedBudgetPart00
import Erdos1052Z11NineOppositePairOccupiedBudgetPart01
import Erdos1052Z11NineOppositePairOccupiedBudgetPart02
import Erdos1052Z11NineOppositePairOccupiedBudgetPart03
import Erdos1052Z11NineOppositePairOccupiedBudgetPart04
import Erdos1052Z11NineOppositePairOccupiedBudgetPart05
import Erdos1052Z11NineOppositePairOccupiedBudgetPart06
import Erdos1052Z11NineOppositePairOccupiedBudgetPart07
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOppositePairOccupiedBudget

open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (occupiedSophieRaw occupiedSophieNormalizer occupied_sophie_pair_cost_of_margins)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 18000

/-- Checked indices for the 340-bit occupied-pair threshold. -/
def oppositePairHighIndices : List ℕ :=
  [5081, 5147, 5227, 5323, 5419, 5801, 5827, 5939, 6011, 6067, 6163, 6299, 6323, 6529, 6553,
   6563, 6569, 6619, 6689, 6691, 6907, 6961, 7211, 7219, 7243, 7321, 7433, 7499, 7529, 7561,
   7691, 7699, 7817, 7873, 8089, 8171, 8377]

private def oppositePairRows : List OccupiedPairBudgetRow :=
  oppositePairRowsPart00 ++ oppositePairRowsPart01 ++ oppositePairRowsPart02
    ++ oppositePairRowsPart03 ++ oppositePairRowsPart04 ++ oppositePairRowsPart05
    ++ oppositePairRowsPart06 ++ oppositePairRowsPart07

private theorem opposite_pair_rows_checked :
    oppositePairRows.all checkOccupiedPairBudgetRow = true := by
  simp only [oppositePairRows, List.all_append,
    opposite_pair_rows_00_checked, opposite_pair_rows_01_checked,
    opposite_pair_rows_02_checked, opposite_pair_rows_03_checked,
    opposite_pair_rows_04_checked, opposite_pair_rows_05_checked,
    opposite_pair_rows_06_checked, opposite_pair_rows_07_checked, Bool.and_self]

private theorem opposite_pair_rows_indices :
    oppositePairRows.map (fun row => (row.index, row.sign)) =
      (4657 :: oppositePairHighIndices).flatMap (fun u => [(u, false), (u, true)]) := by
  decide +kernel

private theorem occupied_pair_cost_of_index {u x q s A B F a b d v : ℕ} (sign : Bool)
    (hu : u ∈ 4657 :: oppositePairHighIndices)
    (hPair : (if sign then plusBlock u else minusBlock u) = x * q)
    (hA : 0 < A) (hB : 0 < B) (hF : 0 < F)
    (hX : x + 1 = 2 * 11 ^ a * A * s) (hQ : q + 1 = 2 * 11 ^ b * B)
    (hS : s + 1 = 2 ^ v * 11 ^ d * F) (hv : v ≤ (u - 1) / 2 + 5)
    (hLow : a ≤ 3 ∨ b ≤ 3) :
    occupiedPairBudget u < A * B * F := by
  have hMember : (u, sign) ∈ oppositePairRows.map (fun row => (row.index, row.sign)) := by
    rw [opposite_pair_rows_indices]
    exact List.mem_flatMap.mpr ⟨u, hu, by cases sign <;> simp⟩
  obtain ⟨row, hr, heq⟩ := List.mem_map.mp hMember
  have hIndex : row.index = u := congrArg Prod.fst heq
  have hSign : row.sign = sign := congrArg Prod.snd heq
  obtain ⟨hMargins, hNorm⟩ :=
    occupied_pair_margins_of_check row (List.all_eq_true.mp opposite_pair_rows_checked row hr)
  rw [hIndex, hSign] at hMargins hNorm
  have hSeed : occupiedSophieNormalizer u sign * (x * q) = occupiedSophieRaw u sign := by
    rw [← hPair]
    exact hNorm
  exact occupied_sophie_pair_cost_of_margins sign hMargins hSeed hA hB hF hX hQ hS hv hLow

/-- At half-index 4657, the occupied Sophie pair and its child spend more
than 318 bits of the ordinary cofactor budget. -/
theorem nine_occupied_sophie_pair_cost_4657 {x q s A B F a b d v : ℕ} (sign : Bool)
    (hPair : (if sign then plusBlock 4657 else minusBlock 4657) = x * q)
    (hA : 0 < A) (hB : 0 < B) (hF : 0 < F)
    (hX : x + 1 = 2 * 11 ^ a * A * s) (hQ : q + 1 = 2 * 11 ^ b * B)
    (hS : s + 1 = 2 ^ v * 11 ^ d * F) (hv : v ≤ (4657 - 1) / 2 + 5)
    (hLow : a ≤ 3 ∨ b ≤ 3) :
    (2 : ℕ) ^ 318 < A * B * F := by
  simpa [occupiedPairBudget] using
    occupied_pair_cost_of_index sign List.mem_cons_self hPair hA hB hF hX hQ hS hv hLow

/-- For the checked higher half-indices, the occupied Sophie pair and its
child spend more than 340 bits of the ordinary cofactor budget. -/
theorem nine_occupied_sophie_pair_cost_after_5081 {u x q s A B F a b d v : ℕ} (sign : Bool)
    (huMember : u ∈ oppositePairHighIndices)
    (hPair : (if sign then plusBlock u else minusBlock u) = x * q)
    (hA : 0 < A) (hB : 0 < B) (hF : 0 < F)
    (hX : x + 1 = 2 * 11 ^ a * A * s) (hQ : q + 1 = 2 * 11 ^ b * B)
    (hS : s + 1 = 2 ^ v * 11 ^ d * F) (hv : v ≤ (u - 1) / 2 + 5)
    (hLow : a ≤ 3 ∨ b ≤ 3) :
    (2 : ℕ) ^ 340 < A * B * F := by
  have hNe : u ≠ 4657 := by
    intro heq
    exact (by decide +kernel : 4657 ∉ oppositePairHighIndices) (heq ▸ huMember)
  simpa only [occupiedPairBudget, if_neg hNe] using
    occupied_pair_cost_of_index sign (List.mem_cons_of_mem _ huMember) hPair hA hB hF hX hQ hS hv hLow

#print axioms nine_occupied_sophie_pair_cost_4657
#print axioms nine_occupied_sophie_pair_cost_after_5081

end OMA.Erdos1052Z11NineOppositePairOccupiedBudget
