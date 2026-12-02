import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4099

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 16400

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(3907, 109397), (3911, 26094193), (3917, 78341),
   (3929, 550061), (3943, 15773), (3947, 5505064247701741),
   (3967, 63473), (3989, 3909221), (4001, 31615373869),
   (4003, 14122263761), (4007, 80141), (4013, 2105284009),
   (4019, 241141), (4021, 527941217), (4027, 112757),
   (4049, 8988781), (4051, 5111600413), (4057, 2142097),
   (4073, 94900901), (4079, 1749630237689), (4091, 6381961),
   (4099, 98377)]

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
  decide (s ∈ [3919, 3923, 3931, 4093] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 63).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 3900 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 3900 through 4099
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through4099 {s : ℕ}
    (hLo : 3900 ≤ s) (hHi : s < 4100) (hPrime : s.Prime) :
    s ∈ [3919, 3923, 3931, 4093] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 3900 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough4099 : ℕ → ℕ
  | 3919 => 13556
  | 3923 => 13571
  | 3931 => 13598
  | 4093 => 14158
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through4099 {s : ℕ}
    (hs : s ∈ [3919, 3923, 3931, 4093]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough4099 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough4099 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through4099
#print axioms terminal_residue_of_retained_eleven_half_through4099

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4099
