import Erdos1052Z11TerminalExclusion4009Kernel
import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalTightOddDataAt2362
import Erdos1052Z11Weight4048And4049ChecksSoundness
import Erdos1052Z11TerminalCRTAt2362
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierList4009)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11TerminalCRTAt2362 (terminalCRTCheck terminal_crt_check_sound)
open OMA.Erdos1052Z11TerminalExclusion4018
  (terminalFermatRowGood4018 terminal_not_prime_of_lifted_fermat4018)
open OMA.Erdos1052Z11TerminalResidueFilter4009 (terminalResidueFits4009)
open OMA.Erdos1052Z11TerminalTightOddDataAt2362 (tightOddPartLimit2362)
open private no_terminal_of_complement_check from Erdos1052Z11Weight4048And4049ChecksSoundness

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 7000

private theorem terminal_window_weight_mem {w : ℕ} (hw : 4009 ≤ w ∧ w ≤ 4017) :
    w ∈ List.range' 4009 9 :=
  List.mem_range'_1.mpr ⟨hw.1, by omega⟩

theorem terminal_window_cap_eq_4009 {w : ℕ} (hw : 4009 ≤ w ∧ w ≤ 4017) :
    terminalWindowCap4009 w = tightOddPartLimit2362 w := by
  have hCaps : ((List.range' 4009 9).all fun k =>
      decide (terminalWindowCap4009 k = tightOddPartLimit2362 k)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCaps w (terminal_window_weight_mem hw))

theorem no_terminal_in_weight_window4009_at_2362_of_checks {w j B r y : ℕ}
    (hChecked : terminalWindowRangeCheck4009 4009 9 = true)
    (hFermat : (terminalFermatRows4009 w).all
      (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true)
    (hCRT : (terminalCRTRows4009 w).all (fun q => terminalCRTCheck w q) = true)
    (hw : 4009 ≤ w ∧ w ≤ 4017) (hj : j ≤ 42) (hB : B ∈ farTerminalMultiplierList4009)
    (hQ : 11 ^ j * B ≤ tightOddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * B)) (hrMod : r % 3 = 1)
    (hFit : terminalResidueFits4009 w (11 ^ j * B))
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362)
    (hyMod : y % 3 = 1) : False := by
  subst r
  let q := 11 ^ j * B
  let r := nonseedValue2362 w q
  have hBound : q ≤ terminalWindowCap4009 w := by
    rw [terminal_window_cap_eq_4009 hw]
    exact hQ
  have hWeight := List.all_eq_true.mp hChecked w (terminal_window_weight_mem hw)
  have hRow := terminal_window_row_checked_4009 hWeight hB hj hBound hrMod hFit
  unfold terminalExclusionRowCheck4009 at hRow
  rcases Bool.or_eq_true_iff.mp hRow with hComplement | hNonprime
  · exact no_terminal_of_complement_check hComplement hy hDvd hSeed
  rcases Bool.or_eq_true_iff.mp hNonprime with hSmall | hRare
  · obtain ⟨⟨z, d⟩, _, hPair⟩ := List.any_eq_true.mp hSmall
    obtain ⟨_, hOne, hLess, hDiv⟩ : z = q ∧ 1 < d ∧ d < r ∧ d ∣ r :=
      of_decide_eq_true hPair
    exact (hrPrime.eq_one_or_self_of_dvd d hDiv).elim
      (fun hEq => hOne.ne hEq.symm) hLess.ne
  rcases Bool.or_eq_true_iff.mp hRare with hFound | hExceptional
  · obtain ⟨⟨s, a⟩, hMem, hs⟩ := List.mem_map.mp (List.contains_iff_mem.mp hFound)
    change s = q at hs
    subst s
    have hGood := of_decide_eq_true (List.all_eq_true.mp hFermat (q, a) hMem)
    exact terminal_not_prime_of_lifted_fermat4018 hGood hrPrime
  · have hCRTCheck := List.all_eq_true.mp hCRT q (List.contains_iff_mem.mp hExceptional)
    exact terminal_crt_check_sound hCRTCheck (by omega) hrPrime hrMod hy hDvd hSeed hyMod

#print axioms terminal_window_cap_eq_4009
#print axioms no_terminal_in_weight_window4009_at_2362_of_checks

end OMA.Erdos1052Z11TerminalExclusion4009
