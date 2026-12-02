import Erdos1052Z11NearPrimeElevenPeriodicRows
import Erdos1052Z11NearBinaryPrimeWindowCheck
import Erdos1052Z11NearBinarySmallDivisorDataPart01
import Erdos1052Z11NearBinarySmallDivisorDataPart07
import Erdos1052Z11NearBinarySmallDivisorDataPart09
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieLowElevenResidues

open OMA.Erdos1052Z11NearBinarySmallDivisorData
  (divisorRowsPart01 divisorRowsPart07 divisorRowsPart09)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexPass near_binary_prime_index_pass_iff)
open private powMod powMod_eq from Erdos1052Z11NearPrimeElevenPeriodicRows

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

def sophieLowElevenExceptions : List ℕ :=
  [13311, 13313, 26621, 26623, 39931, 39933, 53241, 53243,
   66551, 66553, 79861, 79863, 93171, 93173, 106481, 106483]

private def badResidues : List ℕ := [2, 10, 14639, 14631]

private def rawResidue (r : ℕ) (sign : Bool) : ℕ :=
  ((r + (if sign then 1 else 14640)) ^ 2 + 1) % 14641

private def scanRow (a r : ℕ) : Bool :=
  !(badResidues.contains (rawResidue r true) || badResidues.contains (rawResidue r false)) ||
    sophieLowElevenExceptions.contains (2 * a - 1)

private def scanRun : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, a, r => scanRow a r && scanRun n (a + 1) ((2 * r) % 14641)

private def scanWindow (start length : ℕ) : Bool :=
  scanRun length start (powMod 2 14641 start)

private theorem next_residue (a : ℕ) :
    (2 * ((2 : ℕ) ^ a % 14641)) % 14641 = (2 : ℕ) ^ (a + 1) % 14641 := by
  have h := Nat.ModEq.mul_left 2 (Nat.mod_modEq ((2 : ℕ) ^ a) 14641)
  rw [pow_succ, Nat.mul_comm ((2 : ℕ) ^ a) 2]
  exact h

private theorem row_of_scan_window {start length i : ℕ} (hWindow : scanWindow start length = true)
    (hi : i < length) : scanRow (start + i) ((2 : ℕ) ^ (start + i) % 14641) = true := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    rw [scanWindow, powMod_eq, scanRun] at hWindow
    obtain ⟨hFirst, hTail⟩ := Bool.and_eq_true_iff.mp hWindow
    cases i with
    | zero => simpa only [Nat.add_zero] using hFirst
    | succ i =>
      have hRest : scanWindow (start + 1) length = true := by
        rw [scanWindow, powMod_eq, ← next_residue]
        exact hTail
      have hNext := ih (start := start + 1) (i := i) hRest (by omega)
      rwa [show start + 1 + i = start + (i + 1) by omega] at hNext

private def scanBatch (batch : ℕ) : Bool :=
  (List.range (min 8 (47 - 8 * batch))).all fun i =>
    scanWindow (4912 + 1024 * (8 * batch + i)) 1024

private theorem batch0 : scanBatch 0 = true := by decide +kernel
private theorem batch1 : scanBatch 1 = true := by decide +kernel
private theorem batch2 : scanBatch 2 = true := by decide +kernel
private theorem batch3 : scanBatch 3 = true := by decide +kernel
private theorem batch4 : scanBatch 4 = true := by decide +kernel
private theorem batch5 : scanBatch 5 = true := by decide +kernel
private theorem tail_checked : scanWindow 53040 379 = true := by decide +kernel

private theorem batch_checked {i : ℕ} (hi : i < 6) : scanBatch i = true := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5

private theorem full_window_checked {i : ℕ} (hi : i < 47) : scanWindow (4912 + 1024 * i) 1024 = true := by
  have hBatch := batch_checked (i := i / 8) (by omega)
  have hOffset : i % 8 < min 8 (47 - 8 * (i / 8)) :=
    lt_min (Nat.mod_lt _ (by decide)) (by omega)
  unfold scanBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 8) (List.mem_range.mpr hOffset)
  rwa [Nat.div_add_mod i 8] at hWindow

private theorem scan_checked {a : ℕ} (hLo : 4912 ≤ a) (hHi : a ≤ 53418) :
    scanRow a ((2 : ℕ) ^ a % 14641) = true := by
  by_cases hFull : a < 53040
  · let d := a - 4912
    have hBlock : d / 1024 < 47 := by dsimp only [d]; omega
    have hRow := row_of_scan_window (full_window_checked hBlock)
      (Nat.mod_lt d (by decide : 0 < 1024))
    have hEq : 4912 + 1024 * (d / 1024) + d % 1024 = a := by
      rw [Nat.add_assoc, Nat.div_add_mod]
      exact Nat.add_sub_of_le hLo
    rwa [hEq] at hRow
  · have hOffset : a - 53040 < 379 := by omega
    have hRow := row_of_scan_window tail_checked hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hRow

theorem sophie_low_eleven_exception_of_bad_raw {a : ℕ} (hLo : 4912 ≤ a) (hHi : a ≤ 53418)
    (sign : Bool)
    (hBad : (((2 : ℕ) ^ a % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∈
      ([2, 10, 14639, 14631] : List ℕ)) : 2 * a - 1 ∈ sophieLowElevenExceptions := by
  let r := (2 : ℕ) ^ a % 14641
  have hFlag : badResidues.contains (rawResidue r sign) = true := List.contains_iff_mem.mpr hBad
  have hEither : (badResidues.contains (rawResidue r true) || badResidues.contains (rawResidue r false)) = true := by
    apply Bool.or_eq_true_iff.mpr
    cases sign
    · exact Or.inr hFlag
    · exact Or.inl hFlag
  have hCheck := scan_checked hLo hHi
  change (!(badResidues.contains (rawResidue r true) || badResidues.contains (rawResidue r false)) ||
    sophieLowElevenExceptions.contains (2 * a - 1)) = true at hCheck
  simp only [hEither, Bool.not_true, Bool.false_or] at hCheck
  exact List.contains_iff_mem.mp hCheck

private theorem exception_prime_checked :
    sophieLowElevenExceptions.all (fun u =>
      !nearBinaryPrimeIndexPass u || decide (u = 13313 ∨ u = 66553 ∨ u = 79861)) = true := by
  decide +kernel

theorem sophie_low_eleven_exception_prime {u : ℕ} (hu : u ∈ sophieLowElevenExceptions)
    (hp : u.Prime) (hHi : u ≤ 106835) : u = 13313 ∨ u = 66553 ∨ u = 79861 := by
  have hPass := (near_binary_prime_index_pass_iff hHi).mpr hp
  have hChecked := List.all_eq_true.mp exception_prime_checked u hu
  simp only [hPass, Bool.not_true, Bool.false_or] at hChecked
  exact of_decide_eq_true hChecked

theorem index13313_in_old_part : 13313 ∈ divisorRowsPart01.indices := by
  have hRow := List.contains_iff_mem.mp (by decide +kernel :
    divisorRowsPart01.rows.contains (13313, 266261) = true)
  exact List.mem_map.mpr ⟨(13313, 266261), hRow, rfl⟩

theorem index66553_in_old_part : 66553 ∈ divisorRowsPart07.indices := by
  have hRow := List.contains_iff_mem.mp (by decide +kernel :
    divisorRowsPart07.rows.contains (66553, 42327709) = true)
  exact List.mem_map.mpr ⟨(66553, 42327709), hRow, rfl⟩

theorem index79861_in_old_part : 79861 ∈ divisorRowsPart09.indices := by
  have hRow := List.contains_iff_mem.mp (by decide +kernel :
    divisorRowsPart09.rows.contains (79861, 958333) = true)
  exact List.mem_map.mpr ⟨(79861, 958333), hRow, rfl⟩

#print axioms sophie_low_eleven_exception_of_bad_raw
#print axioms sophie_low_eleven_exception_prime
#print axioms index13313_in_old_part
#print axioms index66553_in_old_part
#print axioms index79861_in_old_part

end OMA.Erdos1052Z11NineSophieLowElevenResidues
