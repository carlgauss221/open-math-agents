import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4899

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 19600

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(4703, 1300718117), (4721, 169957), (4729, 18917),
   (4733, 170389), (4759, 19037), (4783, 286981),
   (4789, 19157), (4793, 10680215615189), (4799, 553363093),
   (4801, 480101), (4813, 1694177), (4817, 328037701),
   (4861, 26455078633), (4871, 1110589), (4877, 1150973),
   (4889, 528013)]

private def validDivisorRow (row : ℕ × ℕ) : Prop :=
  1 < row.2 ∧ row.2 < 25364273089539473407 ∧
    row.2 ∣ (1 + 11 ^ (2 * row.1)) / 122

private instance (row : ℕ × ℕ) : Decidable (validDivisorRow row) := by
  unfold validDivisorRow
  infer_instance

private theorem eleven_divisor_rows_checked :
    elevenDivisorRows.all (fun row => decide (validDivisorRow row)) = true := by
  decide +kernel

private def coveredHalfIndex (s : ℕ) : Bool :=
  decide (s ∈ [4723, 4751, 4787, 4831] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 68).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 4700 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 4700 through 4899
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through4899 {s : ℕ}
    (hLo : 4700 ≤ s) (hHi : s < 4900) (hPrime : s.Prime) :
    s ∈ [4723, 4751, 4787, 4831] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 4700 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
  have hCovered := List.all_eq_true.mp eleven_half_indices_checked s hIndex
  rcases Bool.or_eq_true_iff.mp hCovered with hRetained | hComposite
  · rcases of_decide_eq_true hRetained with hKept | hRows
    · exact Or.inl hKept
    · obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hRows
      exact Or.inr ⟨row.2, of_decide_eq_true
        (List.all_eq_true.mp eleven_divisor_rows_checked row hRow)⟩
  · obtain ⟨d, hTrial, hMod⟩ := List.any_eq_true.mp hComposite
    obtain ⟨hdLo, hdHi⟩ := List.mem_range'_1.mp hTrial
    have hDiv : d ∣ s := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hMod)
    rcases (Nat.dvd_prime hPrime).mp hDiv with hOne | hSelf <;> omega

/-- Strict binary successor weight cuts for the retained eleven half-indices. -/
def terminalWeightCutForHalfThrough4899 : ℕ → ℕ
  | 4723 => 16338
  | 4751 => 16435
  | 4787 => 16559
  | 4831 => 16711
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through4899 {s : ℕ}
    (hs : s ∈ [4723, 4751, 4787, 4831]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough4899 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough4899 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through4899
#print axioms terminal_residue_of_retained_eleven_half_through4899

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4899
