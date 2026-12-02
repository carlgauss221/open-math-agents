import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4499

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 18000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(4337, 2662792690798781), (4349, 9806473121), (4373, 17496390493),
   (4397, 2603833049), (4409, 63154517), (4423, 495377),
   (4441, 795258580701749), (4447, 17789), (4457, 153926953),
   (4463, 89261), (4481, 848698693477), (4493, 53917)]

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
  decide (s ∈ [4327, 4339, 4357, 4363, 4391, 4421, 4451, 4483] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 66).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 4300 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 4300 through 4499
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through4499 {s : ℕ}
    (hLo : 4300 ≤ s) (hHi : s < 4500) (hPrime : s.Prime) :
    s ∈ [4327, 4339, 4357, 4363, 4391, 4421, 4451, 4483] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 4300 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough4499 : ℕ → ℕ
  | 4327 => 14967
  | 4339 => 15009
  | 4357 => 15071
  | 4363 => 15092
  | 4391 => 15189
  | 4421 => 15293
  | 4451 => 15397
  | 4483 => 15508
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through4499 {s : ℕ}
    (hs : s ∈ [4327, 4339, 4357, 4363, 4391, 4421, 4451, 4483]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough4499 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough4499 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through4499
#print axioms terminal_residue_of_retained_eleven_half_through4499

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4499
