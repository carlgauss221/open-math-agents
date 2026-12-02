import Erdos1052Z11SophieNoLinkArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open private alpha smallBlockCheck blockChecks block_checks small_block_weight
  from Erdos1052Z11SophieSourceBudget
open private one_large_at_7522_impossible two_large_has_at_most_one_small
  from Erdos1052Z11SophieNoLinkArithmetic

set_option exponentiation.threshold 9000
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

private theorem successor_budget_le {D cap a C k : ℕ} (hD : D ≤ 10 ^ 192)
    (hCap : cap ≤ C) (ha : a ≤ k) :
    2 * D * 10 ^ cap * 11 ^ a ≤ 2 * 10 ^ (192 + C) * 11 ^ k := by
  rw [Nat.mul_assoc 2 D, Nat.pow_add 10]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hD (Nat.pow_le_pow_right (by decide) hCap)))
    (Nat.pow_le_pow_right (by decide) ha)

private theorem alpha_counts {i : ℕ} (hi : i ∈ List.range' 1 5) :
    (i ≤ 2 → alpha i ≤ 87) ∧ (i ≤ 3 → alpha i ≤ 129) ∧ (i ≤ 4 → alpha i ≤ 173) := by
  have hAll : (List.range' 1 5).all (fun i => decide
      ((i ≤ 2 → alpha i ≤ 87) ∧ (i ≤ 3 → alpha i ≤ 129) ∧ (i ≤ 4 → alpha i ≤ 173))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hAll i hi)

/-- A normalized block with one large prime whose successor has no large
divisor fixes the binary exponent and forces the small factors into that block. -/
theorem unlinked_single_block_counts {m D cap u s a l i : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318 ∨ m = 7522)
    (hD : D ≤ 10 ^ 192) (hCap : cap ≤ 503) (hi : 1 ≤ i) (hil : i ≤ l) (hl : l ≤ 5)
    (hA : block m negative = u * s) (hs : s ≤ 10 ^ (45 * i))
    (haDvd : 11 ^ a ∣ u + 1)
    (hSingle : block m negative * exteriorFloor ^ (l - i) < 2 * D * 10 ^ cap * 11 ^ a) :
    (m = 5314 ∨ m = 5318) ∧ 3 ≤ i ∧ l - i ≤ 1 ∧ 100 ≤ a ∧
      (cap ≤ 445 → 4 ≤ i ∧ l = i ∧ 156 ≤ a) := by
  have hi5 : i ≤ 5 := hil.trans hl
  have hmSmall : m = 5314 ∨ m = 5318 := by
    rcases or_assoc.mpr hm with hm | rfl
    · exact hm
    · have hsCap : s ≤ 10 ^ 225 := hs.trans
        (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (Nat.mul_le_mul_left 45 hi5))
      exact (one_large_at_7522_impossible negative hD hCap hsCap hA haDvd hSingle).elim
  have hRows := block_checks hmSmall negative
  simp only [blockChecks, Bool.and_eq_true] at hRows
  obtain ⟨⟨hSizeRow, hSmallRows⟩, _⟩ := hRows
  have hSize : 10 ^ 799 < block m negative := (of_decide_eq_true hSizeRow).1
  have hiMem : i ∈ List.range' 1 5 := List.mem_range'_1.mpr ⟨hi, by omega⟩
  have hSmall := of_decide_eq_true (List.all_eq_true.mp hSmallRows i hiMem)
  have haAlpha : a ≤ alpha i := by
    have h := small_block_weight hA haDvd hSmall.1 ((Nat.add_le_add_left hs _).trans_lt hSmall.2)
    omega
  obtain ⟨hAlpha2, hAlpha3, hAlpha4⟩ := alpha_counts hiMem
  have hABound : block m negative < 2 * D * 10 ^ cap * 11 ^ a :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < exteriorFloor))).trans_lt hSingle
  have ha100 : 100 ≤ a := by
    by_contra! h
    have hBudget := successor_budget_le hD hCap (show a ≤ 99 by omega)
    exact hSize.not_ge ((hABound.trans_le hBudget).trans (by decide +kernel)).le
  have hi3 : 3 ≤ i := by
    by_contra! h
    have h := haAlpha.trans (hAlpha2 (by omega))
    omega
  have hDiff := two_large_has_at_most_one_small negative hmSmall hD hCap hl hs hA haDvd hSingle
  refine ⟨hmSmall, hi3, hDiff, ha100, fun hFar => ?_⟩
  have ha156 : 156 ≤ a := by
    by_contra! h
    have hBudget := successor_budget_le hD hFar (show a ≤ 155 by omega)
    exact hSize.not_ge ((hABound.trans_le hBudget).trans (by decide +kernel)).le
  have hi4 : 4 ≤ i := by
    by_contra! h
    have h := haAlpha.trans (hAlpha3 (by omega))
    omega
  have hAllSmall : l = i := by
    by_contra hne
    have hi4' : i ≤ 4 := by omega
    have hBudget := successor_budget_le hD hFar (haAlpha.trans (hAlpha4 hi4'))
    have hFloor : exteriorFloor ≤ exteriorFloor ^ (l - i) := by
      exact (Nat.pow_one exteriorFloor) ▸ Nat.pow_le_pow_right (by decide) (show 1 ≤ l - i by omega)
    have hLow : 10 ^ 799 * exteriorFloor ≤ block m negative * exteriorFloor ^ (l - i) :=
      Nat.mul_le_mul hSize.le hFloor
    exact (by decide +kernel : 2 * 10 ^ 637 * 11 ^ 173 ≤ 10 ^ 799 * exteriorFloor).not_gt
      ((hLow.trans_lt hSingle).trans_le hBudget)
  exact ⟨hi4, hAllSmall, ha156⟩

#print axioms unlinked_single_block_counts

end OMA.Erdos1052Z11SophieSourceBudget
