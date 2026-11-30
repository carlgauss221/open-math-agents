import Erdos1052Z11SingleSophieBinaryCatalogs
import Erdos1052Z11HighSophieIndexChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallBinarySupportRows

open OMA.Erdos1052Z11SingleSophieBinaryCatalogs
  (farSingleSophieBinaryIndices nearSingleSophieBinaryIndices
    farSingleSophieBinaryIndexList nearSingleSophieBinaryIndexList
    far_single_sophie_binary_index_list_eq near_single_sophie_binary_index_list_eq)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open private not_dvd_of_mod_add_lt from Erdos1052Z11HighSophieIndexChecks

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 4000

/-- Each row records the half-index, modulus exponent and cofactor bound exponent. -/
def farSmallBinarySupportRows : List (ℕ × ℕ × ℕ) := [
  (2557, 148, 152), (2591, 158, 163), (2657, 177, 182), (2659, 178, 184),
  (2897, 246, 255), (2971, 268, 276), (3011, 279, 289), (3041, 288, 298),
  (3083, 300, 311), (3217, 339, 352), (3251, 349, 362), (3373, 384, 397),
  (3389, 389, 403)]

def nearSmallBinarySupportRows : List (ℕ × ℕ × ℕ) := [
  (2557, 128, 131), (2591, 138, 142), (2657, 157, 162), (2659, 157, 161),
  (2897, 226, 234), (2971, 248, 257), (3011, 259, 267), (3041, 268, 277),
  (3083, 280, 290), (3217, 319, 331), (3251, 329, 341), (3373, 364, 377),
  (3389, 368, 381), (3533, 410, 425)]

private def rowCheck (M lower cutoff upper : ℕ) (row : ℕ × ℕ × ℕ) : Bool :=
  let (s, k, a) := row
  decide (lower ≤ a ∧ (cutoff < s → upper ≤ a) ∧
    10 * 11 ^ (k - 1) * (10 ^ 194 * M) < sophieMinus s ∧
    10 * 11 ^ (k - 1) * (10 ^ 194 * M) < sophiePlus s ∧
    sophieMinus s % 11 ^ k + 5 * 10 ^ a < 11 ^ k ∧
    sophiePlus s % 11 ^ k + 5 * 10 ^ a < 11 ^ k)

private theorem far_row_indices :
    farSmallBinarySupportRows.map Prod.fst = farSingleSophieBinaryIndexList := by
  decide +kernel

private theorem near_row_indices :
    nearSmallBinarySupportRows.map Prod.fst = nearSingleSophieBinaryIndexList := by
  decide +kernel

private theorem far_rows_checked :
    farSmallBinarySupportRows.all (rowCheck (10 ^ 421) 152 3251 397) = true := by
  decide +kernel

private theorem near_rows_checked :
    nearSmallBinarySupportRows.all (rowCheck (10 ^ 442) 131 3389 425) = true := by
  decide +kernel

private theorem support_row_of_map_mem {rows : List (ℕ × ℕ × ℕ)}
    {M lower cutoff upper s : ℕ}
    (hCheck : rows.all (rowCheck M lower cutoff upper) = true)
    (hs : s ∈ rows.map Prod.fst) :
    ∃ k a, (s, k, a) ∈ rows ∧ lower ≤ a ∧ (cutoff < s → upper ≤ a) ∧
      10 * 11 ^ (k - 1) * (10 ^ 194 * M) < sophieMinus s ∧
      10 * 11 ^ (k - 1) * (10 ^ 194 * M) < sophiePlus s ∧
      ∀ d : ℕ, 0 < d → d ≤ 5 * 10 ^ a →
        (¬ 11 ^ k ∣ sophieMinus s + d) ∧ (¬ 11 ^ k ∣ sophiePlus s + d) := by
  obtain ⟨⟨i, k, a⟩, hRow, hi⟩ := List.mem_map.mp hs
  change i = s at hi
  subst i
  obtain ⟨hLower, hUpper, hMinus, hPlus, hMinusResidue, hPlusResidue⟩ :
      lower ≤ a ∧ (cutoff < s → upper ≤ a) ∧
      10 * 11 ^ (k - 1) * (10 ^ 194 * M) < sophieMinus s ∧
      10 * 11 ^ (k - 1) * (10 ^ 194 * M) < sophiePlus s ∧
      sophieMinus s % 11 ^ k + 5 * 10 ^ a < 11 ^ k ∧
      sophiePlus s % 11 ^ k + 5 * 10 ^ a < 11 ^ k :=
    of_decide_eq_true (List.all_eq_true.mp hCheck (s, k, a) hRow)
  exact ⟨k, a, hRow, hLower, hUpper, hMinus, hPlus, fun _ hdPos hdLe =>
    ⟨not_dvd_of_mod_add_lt hdPos ((Nat.add_le_add_left hdLe _).trans_lt hMinusResidue),
      not_dvd_of_mod_add_lt hdPos ((Nat.add_le_add_left hdLe _).trans_lt hPlusResidue)⟩⟩

/-- A far half-index has a row with the certified factor bounds and residue obstruction. -/
theorem far_small_binary_support_row_of_mem {s : ℕ} (hs : s ∈ farSingleSophieBinaryIndices) :
    ∃ k a, (s, k, a) ∈ farSmallBinarySupportRows ∧ 152 ≤ a ∧ (3251 < s → 397 ≤ a) ∧
      10 * 11 ^ (k - 1) * (10 ^ 194 * 10 ^ 421) < sophieMinus s ∧
      10 * 11 ^ (k - 1) * (10 ^ 194 * 10 ^ 421) < sophiePlus s ∧
      ∀ d : ℕ, 0 < d → d ≤ 5 * 10 ^ a →
        (¬ 11 ^ k ∣ sophieMinus s + d) ∧ (¬ 11 ^ k ∣ sophiePlus s + d) := by
  apply support_row_of_map_mem far_rows_checked
  rw [far_row_indices]
  exact List.mem_toFinset.mp (far_single_sophie_binary_index_list_eq.symm ▸ hs)

/-- A near half-index has a row with the certified factor bounds and residue obstruction. -/
theorem near_small_binary_support_row_of_mem {s : ℕ} (hs : s ∈ nearSingleSophieBinaryIndices) :
    ∃ k a, (s, k, a) ∈ nearSmallBinarySupportRows ∧ 131 ≤ a ∧ (3389 < s → 425 ≤ a) ∧
      10 * 11 ^ (k - 1) * (10 ^ 194 * 10 ^ 442) < sophieMinus s ∧
      10 * 11 ^ (k - 1) * (10 ^ 194 * 10 ^ 442) < sophiePlus s ∧
      ∀ d : ℕ, 0 < d → d ≤ 5 * 10 ^ a →
        (¬ 11 ^ k ∣ sophieMinus s + d) ∧ (¬ 11 ^ k ∣ sophiePlus s + d) := by
  apply support_row_of_map_mem near_rows_checked
  rw [near_row_indices]
  exact List.mem_toFinset.mp (near_single_sophie_binary_index_list_eq.symm ▸ hs)

#print axioms far_small_binary_support_row_of_mem
#print axioms near_small_binary_support_row_of_mem

end OMA.Erdos1052Z11SmallBinarySupportRows
