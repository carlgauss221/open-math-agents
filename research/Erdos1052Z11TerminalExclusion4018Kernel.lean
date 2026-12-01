import Erdos1052Z11Weight4048And4049ChecksKernel
import Erdos1052Z11FarTerminalMultiplierData4018
import Erdos1052Z11TerminalResidueFilter4018
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierTree4018)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11TerminalResidueFilter4018 (terminalResidueFits4018)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 7000

def terminalSmallFactorCheck4018 (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (terminalDivisorRows4018 w).any fun (z, d) => decide (z = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

def terminalExclusionRowCheck4018 (w q : ℕ) : Bool :=
  weight4048And4049ComplementCheck (nonseedValue2362 w q) ||
    (terminalSmallFactorCheck4018 w q ||
      (((terminalFermatRows4018 w).map Prod.fst).contains q ||
        decide (w = 4025 ∧ q = 38330783477767)))

def terminalFilteredRowCheck4018 (w q : ℕ) : Bool :=
  if nonseedValue2362 w q % 3 = 1 ∧ terminalResidueFits4018 w q then
    terminalExclusionRowCheck4018 w q
  else true

/-- Inspect successive powers of eleven up to the weight's cutoff. -/
def terminalPowerCheck4018 (cap : ℕ) (check : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, q =>
    if q ≤ cap then check q && terminalPowerCheck4018 cap check fuel (11 * q)
    else true

theorem terminal_power_checked_4018 {cap fuel j B : ℕ} {check : ℕ → Bool}
    (hChecked : terminalPowerCheck4018 cap check fuel B = true)
    (hj : j < fuel) (hQ : 11 ^ j * B ≤ cap) : check (11 ^ j * B) = true := by
  induction fuel generalizing j B with
  | zero => omega
  | succ fuel ih =>
    have hB : B ≤ cap :=
      (Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).trans hQ
    rw [terminalPowerCheck4018, if_pos hB] at hChecked
    obtain ⟨hHead, hTail⟩ := Bool.and_eq_true_iff.mp hChecked
    cases j with
    | zero => simpa only [pow_zero, one_mul] using hHead
    | succ j =>
      have hRest := ih (j := j) (B := 11 * B) hTail (by omega)
        (by simpa only [pow_succ, Nat.mul_assoc] using hQ)
      simpa only [pow_succ, Nat.mul_assoc] using hRest

/-- Address subtrees without copying any values of the multiplier catalogue. -/
def terminalSubtree4018 (tree : CoreTree) : List Bool → CoreTree
  | [] => tree
  | i :: rest =>
    match tree with
    | .leaf _ => tree
    | .branch _ _ left right => terminalSubtree4018 (if i then right else left) rest

private def terminalTreeAll4018 (check : ℕ → Bool) : CoreTree → Bool
  | .leaf values => values.all check
  | .branch _ _ left right => terminalTreeAll4018 check left && terminalTreeAll4018 check right

def terminalWindowTreeCheck4018 (w : ℕ) (tree : CoreTree) : Bool :=
  terminalTreeAll4018 (terminalPowerCheck4018 (terminalWindowCap4018 w)
    (terminalFilteredRowCheck4018 w) 38) tree

theorem terminal_window_tree_join_4018 {w size pivot : ℕ} {left right : CoreTree}
    (hLeft : terminalWindowTreeCheck4018 w left = true)
    (hRight : terminalWindowTreeCheck4018 w right = true) :
    terminalWindowTreeCheck4018 w (.branch size pivot left right) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem terminal_tree_all_of_mem_4018 {check : ℕ → Bool} {tree : CoreTree} {B : ℕ}
    (hCheck : terminalTreeAll4018 check tree = true) (hB : B ∈ tree.toList) : check B = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck B hB
  | branch _ _ left right ihLeft ihRight =>
    obtain ⟨hLeft,hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hB with hBL | hBR
    · exact ihLeft hLeft hBL
    · exact ihRight hRight hBR

theorem terminal_window_row_checked_4018 {w j B : ℕ} {tree : CoreTree}
    (hCheck : terminalWindowTreeCheck4018 w tree = true) (hB : B ∈ tree.toList)
    (hj : j ≤ 37) (hQ : 11 ^ j * B ≤ terminalWindowCap4018 w)
    (hMod : nonseedValue2362 w (11 ^ j * B) % 3 = 1)
    (hFit : terminalResidueFits4018 w (11 ^ j * B)) :
    terminalExclusionRowCheck4018 w (11 ^ j * B) = true := by
  have hPowers := terminal_tree_all_of_mem_4018 hCheck hB
  have hRow := terminal_power_checked_4018 hPowers (Nat.lt_succ_of_le hj) hQ
  have hGuard : nonseedValue2362 w (11 ^ j * B) % 3 = 1 ∧
      terminalResidueFits4018 w (11 ^ j * B) := ⟨hMod, hFit⟩
  simpa only [terminalFilteredRowCheck4018, if_pos hGuard] using hRow

def terminalWindowRangeCheck4018 (start count : ℕ) : Bool :=
  (List.range' start count).all fun w => terminalWindowTreeCheck4018 w farTerminalMultiplierTree4018

theorem terminal_window_single_weight_4018 {w : ℕ}
    (hCheck : terminalWindowTreeCheck4018 w farTerminalMultiplierTree4018 = true) :
    terminalWindowRangeCheck4018 w 1 = true := by
  change (terminalWindowTreeCheck4018 w farTerminalMultiplierTree4018 && true) = true
  simpa only [Bool.and_true] using hCheck

theorem terminal_window_range_append_4018 {w n m : ℕ}
    (hFirst : terminalWindowRangeCheck4018 w n = true)
    (hSecond : terminalWindowRangeCheck4018 (w + n) m = true) :
    terminalWindowRangeCheck4018 w (n + m) = true := by
  unfold terminalWindowRangeCheck4018 at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

end OMA.Erdos1052Z11TerminalExclusion4018
