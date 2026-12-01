import Erdos1052Z11TerminalExclusion4018Kernel
import Erdos1052Z11FarTerminalMultiplierData4009
import Erdos1052Z11TerminalResidueFilter4009
import Erdos1052Z11TerminalExclusion4009WitnessData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierTree4009)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11TerminalResidueFilter4009 (terminalResidueFits4009)
open OMA.Erdos1052Z11TerminalExclusion4018 (terminalPowerCheck4018 terminal_power_checked_4018)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)
open private terminalTreeAll4018 terminal_tree_all_of_mem_4018
  from Erdos1052Z11TerminalExclusion4018Kernel

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 7000

def terminalSmallFactorCheck4009 (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (terminalDivisorRows4009 w).any fun (z, d) => decide (z = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

def terminalExclusionRowCheck4009 (w q : ℕ) : Bool :=
  weight4048And4049ComplementCheck (nonseedValue2362 w q) ||
    (terminalSmallFactorCheck4009 w q ||
      (((terminalFermatRows4009 w).map Prod.fst).contains q ||
        (terminalCRTRows4009 w).contains q))

def terminalFilteredRowCheck4009 (w q : ℕ) : Bool :=
  if nonseedValue2362 w q % 3 = 1 ∧ terminalResidueFits4009 w q then
    terminalExclusionRowCheck4009 w q
  else true

def terminalWindowTreeCheck4009 (w : ℕ) (tree : CoreTree) : Bool :=
  terminalTreeAll4018 (terminalPowerCheck4018 (terminalWindowCap4009 w)
    (terminalFilteredRowCheck4009 w) 43) tree

theorem terminal_window_tree_join_4009 {w size pivot : ℕ} {left right : CoreTree}
    (hLeft : terminalWindowTreeCheck4009 w left = true)
    (hRight : terminalWindowTreeCheck4009 w right = true) :
    terminalWindowTreeCheck4009 w (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

theorem terminal_window_row_checked_4009 {w j B : ℕ} {tree : CoreTree}
    (hCheck : terminalWindowTreeCheck4009 w tree = true) (hB : B ∈ tree.toList)
    (hj : j ≤ 42) (hQ : 11 ^ j * B ≤ terminalWindowCap4009 w)
    (hMod : nonseedValue2362 w (11 ^ j * B) % 3 = 1)
    (hFit : terminalResidueFits4009 w (11 ^ j * B)) :
    terminalExclusionRowCheck4009 w (11 ^ j * B) = true := by
  have hPowers := terminal_tree_all_of_mem_4018 hCheck hB
  have hRow := terminal_power_checked_4018 hPowers (Nat.lt_succ_of_le hj) hQ
  have hGuard : nonseedValue2362 w (11 ^ j * B) % 3 = 1 ∧
      terminalResidueFits4009 w (11 ^ j * B) := ⟨hMod, hFit⟩
  simpa only [terminalFilteredRowCheck4009, if_pos hGuard] using hRow

def terminalWindowRangeCheck4009 (start count : ℕ) : Bool :=
  (List.range' start count).all fun w => terminalWindowTreeCheck4009 w farTerminalMultiplierTree4009

theorem terminal_window_single_weight_4009 {w : ℕ}
    (hCheck : terminalWindowTreeCheck4009 w farTerminalMultiplierTree4009 = true) :
    terminalWindowRangeCheck4009 w 1 = true := by
  change (terminalWindowTreeCheck4009 w farTerminalMultiplierTree4009 && true) = true
  simpa only [Bool.and_true] using hCheck

theorem terminal_window_range_append_4009 {w n m : ℕ}
    (hFirst : terminalWindowRangeCheck4009 w n = true)
    (hSecond : terminalWindowRangeCheck4009 (w + n) m = true) :
    terminalWindowRangeCheck4009 w (n + m) = true := by
  unfold terminalWindowRangeCheck4009 at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

#print axioms terminal_window_row_checked_4009

end OMA.Erdos1052Z11TerminalExclusion4009
