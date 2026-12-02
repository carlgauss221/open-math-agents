import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6539

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 26160

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(6317, 59657749), (6323, 82907177), (6329, 188806729),
   (6343, 25373), (6353, 21823927249), (6359, 50873),
   (6361, 575010279089), (6367, 33923377), (6373, 553380337),
   (6379, 17695875227357), (6397, 434755012217), (6421, 161038681),
   (6427, 1651916410909), (6449, 51593), (6451, 36886089501473),
   (6469, 51777877), (6473, 2226713), (6521, 313009)]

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
  decide (s ∈ [6301, 6311, 6337, 6389, 6481, 6491, 6529] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 79).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 6300 240).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 6300 through 6539
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through6539 {s : ℕ}
    (hLo : 6300 ≤ s) (hHi : s < 6540) (hPrime : s.Prime) :
    s ∈ [6301, 6311, 6337, 6389, 6481, 6491, 6529] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 6300 240 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough6539 : ℕ → ℕ
  | 6301 => 21796
  | 6311 => 21831
  | 6337 => 21921
  | 6389 => 22101
  | 6481 => 22419
  | 6491 => 22454
  | 6529 => 22585
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through6539 {s : ℕ}
    (hs : s ∈ [6301, 6311, 6337, 6389, 6481, 6491, 6529]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough6539 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough6539 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through6539
#print axioms terminal_residue_of_retained_eleven_half_through6539

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6539
