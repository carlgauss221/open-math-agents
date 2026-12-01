import Erdos1052Z11FarHighBinaryDivisorKernel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate

open private witnessCheck witness_divides trialDivisors hasTrialDivisor indexCheck
  from Erdos1052Z11FarHighBinaryDivisorKernel

private theorem not_prime_of_trial_divisor {s : ℕ} (hLo : 14203 ≤ s)
    (h : hasTrialDivisor s = true) : ¬ s.Prime := by
  have hBounds : trialDivisors.all (fun d => decide (1 < d ∧ d < 14203)) = true := by
    decide +kernel
  obtain ⟨d, hd, hRem⟩ := List.any_eq_true.mp h
  obtain ⟨hdLo, hdHi⟩ : 1 < d ∧ d < 14203 :=
    of_decide_eq_true (List.all_eq_true.mp hBounds d hd)
  intro hs
  rcases (Nat.dvd_prime hs).mp (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hRem)) with hOne | hEq
  · exact hdLo.ne' hOne
  · exact (hdHi.trans_le hLo).ne hEq

/-- Use the checked divisor tests in blocks of width 512, stopping at 24247. -/
def farMiddleBinarySliceCheck (start : ℕ) (survivors : List ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  let witnesses := rows.map Prod.fst
  rows.all witnessCheck &&
    (List.range (min 512 (24247 - start))).all
      (fun offset => indexCheck survivors witnesses (start + offset))

theorem far_middle_binary_slice_cases_of_checked {s start : ℕ} {survivors : List ℕ}
    {rows : List (ℕ × ℕ)}
    (hCheck : farMiddleBinarySliceCheck start survivors rows = true)
    (hs : s.Prime) (hLo : 14203 ≤ s) (hHi : s < 24247)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) (hStart : start ≤ s) (hEnd : s < start + 512) :
    s ∈ survivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hWitnesses, hCovered⟩ := Bool.and_eq_true_iff.mp hCheck
  have hOffset : s - start < min 512 (24247 - start) := by omega
  have hCandidate := List.all_eq_true.mp hCovered (s - start) (List.mem_range.mpr hOffset)
  have hOuterHi : s < 52109 := hHi.trans (by decide)
  rw [Nat.add_sub_of_le hStart, indexCheck, if_pos ⟨hOuterHi, hMod⟩] at hCandidate
  rcases of_decide_eq_true hCandidate with hComposite | hKeep | hFound
  · exact (not_prime_of_trial_divisor hLo hComposite hs).elim
  · exact Or.inl hKeep
  · obtain ⟨⟨s', d⟩, hRow, rfl⟩ := List.mem_map.mp hFound
    exact Or.inr ⟨d, witness_divides (List.all_eq_true.mp hWitnesses (s', d) hRow)⟩

#print axioms far_middle_binary_slice_cases_of_checked

end OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate
