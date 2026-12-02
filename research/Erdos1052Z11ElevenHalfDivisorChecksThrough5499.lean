import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5499

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 22000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(5323, 3321553), (5347, 149717), (5351, 4638653477),
   (5381, 174000017), (5387, 107741), (5407, 193224553),
   (5413, 7440276761), (5417, 22144697), (5419, 274808329),
   (5437, 506228197), (5441, 27422641), (5443, 1502269),
   (5449, 10200529), (5471, 306377), (5477, 18263363213),
   (5479, 593660609), (5483, 79599671821)]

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
  decide (s ∈ [5303, 5309, 5333, 5393, 5399, 5431] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 73).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 5300 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 5300 through 5499
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through5499 {s : ℕ}
    (hLo : 5300 ≤ s) (hHi : s < 5500) (hPrime : s.Prime) :
    s ∈ [5303, 5309, 5333, 5393, 5399, 5431] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 5300 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough5499 : ℕ → ℕ
  | 5303 => 18344
  | 5309 => 18365
  | 5333 => 18447
  | 5393 => 18655
  | 5399 => 18676
  | 5431 => 18786
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through5499 {s : ℕ}
    (hs : s ∈ [5303, 5309, 5333, 5393, 5399, 5431]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5499 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5499 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through5499
#print axioms terminal_residue_of_retained_eleven_half_through5499

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5499
