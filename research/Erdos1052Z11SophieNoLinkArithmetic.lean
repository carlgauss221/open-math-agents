import Erdos1052Z11SophieTerminalResidue
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open private alpha smallBlockCheck blockChecks block_checks small_block_weight
  from Erdos1052Z11SophieSourceBudget

set_option exponentiation.threshold 9000
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

private theorem single_budget_le {D cap a k : ℕ} (hD : D ≤ 10 ^ 192)
    (hCap : cap ≤ 503) (ha : a ≤ k) :
    2 * D * 10 ^ cap * 11 ^ a ≤ 2 * 10 ^ 695 * 11 ^ k := by
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) ha)
  rw [Nat.mul_assoc]
  have hPower : (10 : ℕ) ^ 192 * 10 ^ 503 = 10 ^ 695 := by rw [← Nat.pow_add]
  rw [← hPower]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hD (Nat.pow_le_pow_right (by decide) hCap))

private theorem single_7522_row (negative : Bool) :
    10 ^ 1130 < block 7522 negative ∧
      0 < block 7522 negative % 11 ^ 217 ∧
        block 7522 negative % 11 ^ 217 + 10 ^ 225 < 11 ^ 217 := by
  cases negative <;> decide +kernel

private theorem one_large_at_7522_impossible {D cap p s a k : ℕ} (negative : Bool)
    (hD : D ≤ 10 ^ 192) (hCap : cap ≤ 503) (hs : s ≤ 10 ^ 225)
    (hA : block 7522 negative = p * s) (haDvd : 11 ^ a ∣ p + 1)
    (hSingle : block 7522 negative * exteriorFloor ^ k < 2 * D * 10 ^ cap * 11 ^ a) : False := by
  obtain ⟨hSize, hRes, hGap⟩ := single_7522_row negative
  have ha : a ≤ 216 := by
    have h := small_block_weight hA haDvd hRes ((Nat.add_le_add_left hs _).trans_lt hGap)
    omega
  have hAProd : block 7522 negative ≤ block 7522 negative * exteriorFloor ^ k :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < exteriorFloor))
  have hLe := hAProd.trans (hSingle.trans_le (single_budget_le hD hCap ha)).le
  exact hSize.not_ge (hLe.trans (by decide +kernel))

private theorem two_large_has_at_most_one_small {m D cap p s a l i : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318) (hD : D ≤ 10 ^ 192) (hCap : cap ≤ 503) (hl : l ≤ 5)
    (hs : s ≤ 10 ^ (45*i)) (hA : block m negative = p * s) (haDvd : 11 ^ a ∣ p + 1)
    (hSingle : block m negative * exteriorFloor ^ (l-i) < 2 * D * 10 ^ cap * 11 ^ a) :
    l-i ≤ 1 := by
  by_contra! h
  have hi : i ≤ 3 := by omega
  have hsCap : s ≤ 10 ^ 135 := hs.trans
    (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (Nat.mul_le_mul_left 45 hi))
  have hRows := block_checks hm negative
  simp only [blockChecks, Bool.and_eq_true] at hRows
  obtain ⟨⟨hSize, hSmallRows⟩, _⟩ := hRows
  have hA₀ : 10 ^ 799 < block m negative := (of_decide_eq_true hSize).1
  have hSmall := of_decide_eq_true (List.all_eq_true.mp hSmallRows 3 (by decide : 3 ∈ List.range' 1 5))
  have ha : a ≤ 129 := by
    have h := small_block_weight hA haDvd hSmall.1 ((Nat.add_le_add_left hsCap _).trans_lt hSmall.2)
    change a < 130 at h
    omega
  have hLower : 10 ^ 799 * exteriorFloor ^ 2 ≤ block m negative * exteriorFloor ^ (l-i) :=
    Nat.mul_le_mul hA₀.le (Nat.pow_le_pow_right (by decide : 0 < exteriorFloor) (by omega))
  have hContradiction := (hLower.trans_lt hSingle).trans_le (single_budget_le hD hCap ha)
  exact (by decide +kernel : 2 * 10 ^ 695 * 11 ^ 129 ≤ 10 ^ 799 * exteriorFloor ^ 2).not_gt hContradiction

/-- With at most five small binary factors, the successor bounds exclude
all three binary exponents in the profile without a large binary link. -/
theorem no_sophie_split_of_five_small {m D cap p q u s t l i a aq au : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318 ∨ m = 7522)
    (hD : D ≤ 10 ^ 192) (hCap : cap ≤ 503) (hi : i ≤ l) (hl : l ≤ 5)
    (hA : block m negative = p * s) (hB : block m (!negative) = q * u * t)
    (hq : 0 < q) (hu : 0 < u) (hs : s ≤ 10 ^ (45*i)) (ht : t ≤ 10 ^ (45*(l-i)))
    (haDvd : 11 ^ a ∣ p + 1) (hqDvd : 11 ^ aq ∣ q + 1) (huDvd : 11 ^ au ∣ u + 1)
    (hSingle : block m negative * exteriorFloor ^ (l-i) < 2 * D * 10 ^ cap * 11 ^ a)
    (hAll : block m negative * block m (!negative) < 8 * D * 10 ^ cap * 11 ^ (a + (aq+au))) : False := by
  have hsCap : s ≤ 10 ^ 225 := hs.trans
    (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (Nat.mul_le_mul_left 45 (hi.trans hl)))
  rcases or_assoc.mpr hm with hmCases | hm
  · have hDiff := two_large_has_at_most_one_small negative hmCases hD hCap hl hs hA haDvd hSingle
    have htCap : t ≤ 10 ^ 45 := ht.trans
      (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (Nat.mul_le_mul_left 45 hDiff))
    exact sophie_split_contradiction negative hmCases hD hCap hA hB hq hu hsCap htCap
      haDvd hqDvd huDvd hAll
  · subst m
    exact one_large_at_7522_impossible negative hD hCap hsCap hA haDvd hSingle

#print axioms no_sophie_split_of_five_small

end OMA.Erdos1052Z11SophieSourceBudget
