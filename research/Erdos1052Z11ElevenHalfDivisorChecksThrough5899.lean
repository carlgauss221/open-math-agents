import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5899

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 23600

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(5717, 1006193), (5741, 390389), (5743, 1191856277),
   (5749, 95134453), (5779, 23117), (5783, 24265469),
   (5791, 69493), (5813, 2851346257), (5827, 58369082309),
   (5843, 6801253), (5849, 2386393), (5861, 42879077),
   (5869, 70429), (5879, 7877861), (5881, 4751849),
   (5897, 142782928777)]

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
  decide (s ∈ [5701, 5711, 5737, 5801, 5807, 5821, 5839, 5851, 5857, 5867] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 75).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 5700 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 5700 through 5899
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through5899 {s : ℕ}
    (hLo : 5700 ≤ s) (hHi : s < 5900) (hPrime : s.Prime) :
    s ∈ [5701, 5711, 5737, 5801, 5807, 5821, 5839, 5851, 5857, 5867] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 5700 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough5899 : ℕ → ℕ
  | 5701 => 19722
  | 5711 => 19755
  | 5737 => 19845
  | 5801 => 20067
  | 5807 => 20088
  | 5821 => 20136
  | 5839 => 20200
  | 5851 => 20240
  | 5857 => 20260
  | 5867 => 20295
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through5899 {s : ℕ}
    (hs : s ∈ [5701, 5711, 5737, 5801, 5807, 5821, 5839, 5851, 5857, 5867]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5899 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5899 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through5899
#print axioms terminal_residue_of_retained_eleven_half_through5899

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5899
