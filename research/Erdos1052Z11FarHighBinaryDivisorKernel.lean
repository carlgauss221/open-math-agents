import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarHighBinaryDivisorCertificate

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

private def witnessCheck (row : ℕ × ℕ) : Bool :=
  let (s, d) := row
  decide (1 < d ∧ d < 10 ^ 19 ∧ 2 * s < 2 ^ 17 ∧
    squarePower (5 * d) 2 17 (2 * s) = 5 * d - 1)

private theorem witness_divides {s d : ℕ} (h : witnessCheck (s, d) = true) :
    1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hLo, hHi, hBits, hResidue⟩ :
      1 < d ∧ d < 10 ^ 19 ∧ 2 * s < 2 ^ 17 ∧
        squarePower (5 * d) 2 17 (2 * s) = 5 * d - 1 := of_decide_eq_true h
  have hMod := (squarePower_modEq (5 * d) 2 17 (2 * s) hBits).add_right 1
  rw [hResidue, Nat.sub_add_cancel (by omega : 1 ≤ 5 * d)] at hMod
  have hDvd : 5 * d ∣ 2 ^ (2 * s) + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hMod.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  exact ⟨hLo, hHi, Nat.dvd_div_of_mul_dvd hDvd⟩

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]

private def hasTrialDivisor (s : ℕ) : Bool :=
  trialDivisors.any fun d => decide (s % d = 0)

private theorem not_prime_of_trial_divisor {s : ℕ} (hLo : 24247 ≤ s)
    (h : hasTrialDivisor s = true) : ¬ s.Prime := by
  have hBounds : trialDivisors.all (fun d => decide (1 < d ∧ d < 24247)) = true := by
    decide +kernel
  obtain ⟨d, hd, hRem⟩ := List.any_eq_true.mp h
  obtain ⟨hdLo, hdHi⟩ : 1 < d ∧ d < 24247 :=
    of_decide_eq_true (List.all_eq_true.mp hBounds d hd)
  intro hs
  rcases (Nat.dvd_prime hs).mp (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hRem)) with hOne | hEq
  · exact hdLo.ne' hOne
  · exact (hdHi.trans_le hLo).ne hEq

private def indexCheck (survivors witnesses : List ℕ) (s : ℕ) : Bool :=
  if s < 52109 ∧ (s % 8 = 1 ∨ s % 8 = 3) then
    decide (hasTrialDivisor s = true ∨ s ∈ survivors ∨ s ∈ witnesses)
  else true

/-- Check modular witnesses and coverage for one block of 512 consecutive indices. -/
def farHighBinarySliceCheck (start : ℕ) (survivors : List ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  let witnesses := rows.map Prod.fst
  rows.all witnessCheck &&
    (List.range 512).all (fun offset => indexCheck survivors witnesses (start + offset))

theorem far_high_binary_slice_cases_of_checked {s start : ℕ} {survivors : List ℕ}
    {rows : List (ℕ × ℕ)}
    (hCheck : farHighBinarySliceCheck start survivors rows = true)
    (hs : s.Prime) (hLo : 24247 ≤ s) (hHi : s < 52109)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) (hStart : start ≤ s) (hEnd : s < start + 512) :
    s ∈ survivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hWitnesses, hCovered⟩ := Bool.and_eq_true_iff.mp hCheck
  have hOffset : s - start < 512 := by omega
  have hCandidate := List.all_eq_true.mp hCovered (s - start) (List.mem_range.mpr hOffset)
  rw [Nat.add_sub_of_le hStart, indexCheck, if_pos ⟨hHi, hMod⟩] at hCandidate
  rcases of_decide_eq_true hCandidate with hComposite | hKeep | hFound
  · exact (not_prime_of_trial_divisor hLo hComposite hs).elim
  · exact Or.inl hKeep
  · obtain ⟨⟨s', d⟩, hRow, rfl⟩ := List.mem_map.mp hFound
    exact Or.inr ⟨d, witness_divides (List.all_eq_true.mp hWitnesses (s', d) hRow)⟩

#print axioms far_high_binary_slice_cases_of_checked

end OMA.Erdos1052Z11FarHighBinaryDivisorCertificate
