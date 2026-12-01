import Erdos1052Z11Weight4048And4049ChecksKernel
import Erdos1052Z11FarTerminalHeavySupportDataAt2362

namespace OMA.Erdos1052Z11TerminalHeavyWeightsAt2362

open OMA.Erdos1052Z11OddPartBoundsAt2362 (oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11FarTerminalHeavySupportDataAt2362 (farTerminalHeavyMultiplierList)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)

set_option exponentiation.threshold 7000

def heavyTerminalOddCapAt2362 (w : ℕ) : ℕ :=
  min (oddPartLimit2362 w) 73743622687695456138006480672450173486484170086073067

/-- Follow successive powers of eleven while the odd part remains within the bound. -/
def heavyTerminalPowerCheck (w cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, q =>
    if q ≤ cap then
      let r := nonseedValue2362 w q
      (if r % 3 = 1 then weight4048And4049ComplementCheck r else true) &&
        heavyTerminalPowerCheck w cap fuel (11 * q)
    else true

def heavyTerminalWeightCheck (w : ℕ) (multipliers : List ℕ) : Bool :=
  let cap := heavyTerminalOddCapAt2362 w
  multipliers.all (heavyTerminalPowerCheck w cap 23)

def heavyTerminalRangeCheck (start count : ℕ) : Bool :=
  (List.range' start count).all fun w => heavyTerminalWeightCheck w farTerminalHeavyMultiplierList

theorem heavy_terminal_power_checked {w cap fuel j B : ℕ}
    (hChecked : heavyTerminalPowerCheck w cap fuel B = true) (hj : j < fuel)
    (hQ : 11 ^ j * B ≤ cap) (hMod : nonseedValue2362 w (11 ^ j * B) % 3 = 1) :
    weight4048And4049ComplementCheck (nonseedValue2362 w (11 ^ j * B)) = true := by
  induction fuel generalizing j B with
  | zero => omega
  | succ fuel ih =>
    have hB : B ≤ cap :=
      (Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).trans hQ
    rw [heavyTerminalPowerCheck, if_pos hB] at hChecked
    obtain ⟨hHead, hTail⟩ := Bool.and_eq_true_iff.mp hChecked
    cases j with
    | zero =>
      have hBase : nonseedValue2362 w B % 3 = 1 := by
        simpa only [pow_zero, one_mul] using hMod
      simpa only [pow_zero, one_mul, if_pos hBase] using hHead
    | succ j =>
      have hRest := ih (j := j) (B := 11 * B) hTail (by omega)
        (by simpa only [pow_succ, Nat.mul_assoc] using hQ)
        (by simpa only [pow_succ, Nat.mul_assoc] using hMod)
      simpa only [pow_succ, Nat.mul_assoc] using hRest

theorem heavy_terminal_weight_of_take_drop {w n : ℕ} {xs : List ℕ}
    (hLeft : heavyTerminalWeightCheck w (xs.take n) = true)
    (hRight : heavyTerminalWeightCheck w (xs.drop n) = true) :
    heavyTerminalWeightCheck w xs = true := by
  unfold heavyTerminalWeightCheck at *
  rw [← List.take_append_drop n xs, List.all_append, hLeft, hRight]
  rfl

theorem heavy_terminal_single_weight {w : ℕ}
    (hCheck : heavyTerminalWeightCheck w farTerminalHeavyMultiplierList = true) :
    heavyTerminalRangeCheck w 1 = true := by
  change (heavyTerminalWeightCheck w farTerminalHeavyMultiplierList && true) = true
  simpa only [Bool.and_true] using hCheck

theorem heavy_terminal_range_append {w n m : ℕ}
    (hFirst : heavyTerminalRangeCheck w n = true)
    (hSecond : heavyTerminalRangeCheck (w + n) m = true) :
    heavyTerminalRangeCheck w (n + m) = true := by
  unfold heavyTerminalRangeCheck at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

end OMA.Erdos1052Z11TerminalHeavyWeightsAt2362
