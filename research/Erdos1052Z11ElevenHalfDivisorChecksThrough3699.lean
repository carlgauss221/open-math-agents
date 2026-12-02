import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3699

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 14800

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(3511, 477497), (3527, 1124802370057), (3529, 22341891960629),
   (3533, 84793), (3539, 283121), (3541, 23757758777),
   (3547, 383077), (3557, 240539009069), (3559, 7772857),
   (3581, 28649), (3583, 1777169), (3607, 15451955161),
   (3613, 381894101), (3617, 1085101), (3623, 75764177),
   (3631, 43573), (3637, 14549), (3643, 131149),
   (3659, 2011201519692111589), (3677, 1648502057), (3691, 44293),
   (3697, 88729)]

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
  decide (s ∈ [3517, 3571, 3593, 3671, 3673] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 59).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 3500 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 3500 through 3699
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through3699 {s : ℕ}
    (hLo : 3500 ≤ s) (hHi : s < 3700) (hPrime : s.Prime) :
    s ∈ [3517, 3571, 3593, 3671, 3673] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 3500 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough3699 : ℕ → ℕ
  | 3517 => 12166
  | 3571 => 12353
  | 3593 => 12429
  | 3671 => 12698
  | 3673 => 12705
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through3699 {s : ℕ}
    (hs : s ∈ [3517, 3571, 3593, 3671, 3673]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough3699 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough3699 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through3699
#print axioms terminal_residue_of_retained_eleven_half_through3699

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3699
