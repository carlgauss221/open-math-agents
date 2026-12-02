import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5699

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 22800

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(5501, 2573411809), (5503, 22013), (5507, 132169),
   (5527, 22109), (5531, 66373), (5557, 440933612941),
   (5563, 2425469), (5569, 22277), (5573, 66877),
   (5581, 13818399733), (5591, 44729), (5623, 733486613),
   (5647, 45838302749), (5653, 22613), (5659, 22637),
   (5669, 136057), (5683, 31984014929), (5689, 273073),
   (5693, 3597977)]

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
  decide (s ∈ [5519, 5521, 5639, 5641, 5651, 5657] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 74).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 5500 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 5500 through 5699
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through5699 {s : ℕ}
    (hLo : 5500 ≤ s) (hHi : s < 5700) (hPrime : s.Prime) :
    s ∈ [5519, 5521, 5639, 5641, 5651, 5657] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 5500 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough5699 : ℕ → ℕ
  | 5519 => 19092
  | 5521 => 19099
  | 5639 => 19506
  | 5641 => 19513
  | 5651 => 19548
  | 5657 => 19569
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through5699 {s : ℕ}
    (hs : s ∈ [5519, 5521, 5639, 5641, 5651, 5657]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5699 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5699 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through5699
#print axioms terminal_residue_of_retained_eleven_half_through5699

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5699
