import Erdos1052Z11ElevenSeedSmallSuccessorWeight
import Erdos1052Z11HighElevenSeedSuccessor2974
import Erdos1052Z11TerminalBudgetCancelsTheSeed

/-! The joint small weight and the eleven cofactor bound the binary power. -/

namespace OMA.Erdos1052Z11BinaryPowerFromCofactorBudget

open OMA.Erdos1052Z11ElevenSeedSmallSuccessorWeight (one_eleven_successor_weight_le)
open OMA.Erdos1052Z11HighElevenSeedSuccessor2974 (terminal_eleven_weight_eq_at_2974)
open OMA.Erdos1052Z11TerminalBudgetCancelsTheSeed (binary_terminal_weight_le_of_seed_budget)

/-- The small eleven weight disappears when its bound is combined with the terminal link. -/
theorem binary_power_le_of_cofactor_budget {e B minimumWeight W W11 w r q y z s : ℕ}
    (hr : 0 < r) (hz : 0 < z) (hs : 0 < s)
    (hOrder : r + 1 ≤ y) (hLink : r ∣ y + 1) (hCoprime : Nat.Coprime 11 r)
    (hSucc : r + 1 = 2 ^ w * q) (hSeed : 122 * (y * z * s) = 1 + 11 ^ e)
    (hExp : minimumWeight + 1 ≤ e) (hCofactor : 122 * s - 1 < 11 ^ (minimumWeight + 1))
    (hJoint : 2 ^ W * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503)
    (hTotal : e ≤ B + W11 + padicValNat 11 (r + 1) +
      padicValNat 11 (y + 1) + padicValNat 11 (z + 1)) :
    2 ^ (W + w) ≤ 11 ^ (B + minimumWeight) * (2 ^ 14 * 10 ^ 503) := by
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hZero
    rw [hZero, Nat.mul_zero] at hSucc
    exact Nat.succ_ne_zero r hSucc
  let v := padicValNat 11 q
  let budget := B + W11 + minimumWeight
  let a := e - (budget + v)
  rw [terminal_eleven_weight_eq_at_2974 hSucc hq] at hTotal
  change e ≤ B + W11 + v + padicValNat 11 (y + 1) + padicValNat 11 (z + 1) at hTotal
  have hSource : 11 ^ a ∣ y + 1 ∨ 11 ^ a ∣ z + 1 := by
    rcases one_eleven_successor_weight_le hExp hs hCofactor hSeed with hySmall | hzSmall
    · have hzHigh : a ≤ padicValNat 11 (z + 1) := by dsimp only [a, budget]; omega
      exact Or.inr ((pow_dvd_pow 11 hzHigh).trans pow_padicValNat_dvd)
    · have hyHigh : a ≤ padicValNat 11 (y + 1) := by dsimp only [a, budget]; omega
      exact Or.inl ((pow_dvd_pow 11 hyHigh).trans pow_padicValNat_dvd)
  have hBudget : e ≤ budget + (a + v) := by dsimp only [a]; omega
  have hw := binary_terminal_weight_le_of_seed_budget hr hz hs hOrder hLink hCoprime hSucc
    (show 11 ^ v ∣ q from pow_padicValNat_dvd) hSeed hSource hBudget
  calc
    2 ^ (W + w) = 2 ^ W * 2 ^ w := pow_add _ _ _
    _ ≤ 2 ^ W * 11 ^ budget := Nat.mul_le_mul_left _ hw
    _ = 11 ^ (B + minimumWeight) * (2 ^ W * 11 ^ W11) := by
      simp only [budget, pow_add]
      ac_rfl
    _ ≤ 11 ^ (B + minimumWeight) * (2 ^ 14 * 10 ^ 503) := Nat.mul_le_mul_left _ hJoint

#print axioms binary_power_le_of_cofactor_budget

end OMA.Erdos1052Z11BinaryPowerFromCofactorBudget
