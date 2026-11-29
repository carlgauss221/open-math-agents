import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

namespace OMA.Erdos1052Z11PureSuccessorsAtSupplyingPair

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- The pure successor forms in the tested interval left by the divisors `3`, `5`, and `7`. -/
def finitePureCandidates : Finset ℕ :=
  {1345499989865120018401, 1505680748169532571647, 1684930904856882839551,
    1885520657412415029247, 2109990468618605821951, 2316779994178213904383,
    2361183241434822606847, 2901236894350583005183, 3914181788698530962623,
    4901617177765477351423, 5381999959460480073607, 6022722992678130286591,
    6138154090526853300223, 6739723619427531358207, 7542082629649660116991,
    8439961874474423287807, 9444732965739290427391, 11386710658032090073087,
    12742289967980176474111, 14259249971681388658687, 15956802918928206528511,
    17520648705972742651903, 17856448263350845964287, 21940604013526283976703,
    29600999777032640404843, 37068479906851422470143, 45546842632128360292351,
    46419790309609328082943, 50969159871920705896447, 57036999886725554634751,
    63827211675712826114047, 71425793053403383857151, 86111999351367681177727,
    96363567882850084585471}

private def divisor (p : ℕ) : ℕ :=
  if 3 ∣ p then 3 else if 5 ∣ p then 5 else 7

private def cell (p : ℕ) : Bool :=
  if 1149339649797187947662 ≤ p ∧ p < 10 ^ 23 ∧ p ∉ finitePureCandidates then
    let d := divisor p
    decide (2 ≤ d ∧ d < p ∧ d ∣ p)
  else true

private def row (a j : ℕ) : Bool :=
  if 0 < a then cell (2 ^ a * 11 ^ j - 1) else true

private theorem checked : ∀ (a : Fin 77) (j : Fin 23), row a j = true := by
  decide +kernel

/-- A prime with a pure successor in the finite window belongs to the list. -/
theorem mem_finitePureCandidates {p : ℕ} (hp : p.Prime)
    (hLower : 1149339649797187947662 ≤ p) (hUpper : p < 10 ^ 23)
    (hShape : ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) : p ∈ finitePureCandidates := by
  obtain ⟨a, j, hEq⟩ := hShape
  have ha : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    have hpOdd := hp.eq_two_or_odd.resolve_left (show p ≠ 2 by omega)
    have hOdd : Odd (11 ^ j : ℕ) := (show Odd (11 : ℕ) by decide).pow
    have hMod := Nat.odd_iff.mp hOdd
    rw [ha0, pow_zero, one_mul] at hEq
    rw [← hEq] at hMod
    omega
  have hCap : p + 1 ≤ 10 ^ 23 := Nat.succ_le_of_lt hUpper
  have ha77 : a < 77 := by
    by_contra! h
    have hA : 2 ^ a ≤ p + 1 := by
      rw [hEq]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
    exact (by decide : ¬ 2 ^ 77 ≤ (10 : ℕ) ^ 23)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hA.trans hCap))
  have hj23 : j < 23 := by
    by_contra! h
    have hJ : 11 ^ j ≤ p + 1 := by
      rw [hEq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < (2 : ℕ)))
    exact (by decide : ¬ 11 ^ 23 ≤ (10 : ℕ) ^ 23)
      ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h).trans (hJ.trans hCap))
  have hRow := checked ⟨a, ha77⟩ ⟨j, hj23⟩
  change row a j = true at hRow
  simp only [row, if_pos ha] at hRow
  rw [← hEq, Nat.add_sub_cancel] at hRow
  by_contra hOut
  have hCond : 1149339649797187947662 ≤ p ∧ p < 10 ^ 23 ∧ p ∉ finitePureCandidates :=
    ⟨hLower, hUpper, hOut⟩
  have hDiv : 2 ≤ divisor p ∧ divisor p < p ∧ divisor p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos hCond] using hRow)
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 hp

end OMA.Erdos1052Z11PureSuccessorsAtSupplyingPair
