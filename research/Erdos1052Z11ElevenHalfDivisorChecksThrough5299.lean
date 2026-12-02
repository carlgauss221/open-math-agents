import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5299

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 21200

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(5101, 841980384629), (5107, 449417), (5113, 204521),
   (5119, 20477), (5147, 802933), (5167, 434029),
   (5189, 557811916637), (5197, 20789), (5231, 41849),
   (5237, 760831361), (5261, 42089), (5273, 2600770153),
   (5281, 1750229021)]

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
  decide (s ∈ [5153, 5171, 5179, 5209, 5227, 5233, 5279, 5297] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 71).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 5100 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 5100 through 5299
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through5299 {s : ℕ}
    (hLo : 5100 ≤ s) (hHi : s < 5300) (hPrime : s.Prime) :
    s ∈ [5153, 5171, 5179, 5209, 5227, 5233, 5279, 5297] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 5100 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough5299 : ℕ → ℕ
  | 5153 => 17825
  | 5171 => 17887
  | 5179 => 17915
  | 5209 => 18019
  | 5227 => 18084
  | 5233 => 18101
  | 5279 => 18261
  | 5297 => 18323
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through5299 {s : ℕ}
    (hs : s ∈ [5153, 5171, 5179, 5209, 5227, 5233, 5279, 5297]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5299 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5299 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through5299
#print axioms terminal_residue_of_retained_eleven_half_through5299

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5299
