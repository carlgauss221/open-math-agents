import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3499

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 14000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(3301, 498477409), (3307, 13229), (3313, 371057),
   (3319, 3863317), (3323, 265841), (3347, 204333552503617),
   (3359, 35587785894454309), (3361, 53777), (3371, 364069),
   (3389, 2955209), (3391, 5684576650137013), (3407, 190793),
   (3413, 68261), (3449, 14811314826521), (3457, 13829),
   (3467, 1899917), (3469, 13877), (3491, 87749777),
   (3499, 97973)]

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
  decide (s ∈ [3329, 3331, 3343, 3373, 3433, 3461, 3463] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 58).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 3300 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 3300 through 3499
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through3499 {s : ℕ}
    (hLo : 3300 ≤ s) (hHi : s < 3500) (hPrime : s.Prime) :
    s ∈ [3329, 3331, 3343, 3373, 3433, 3461, 3463] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 3300 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough3499 : ℕ → ℕ
  | 3329 => 11515
  | 3331 => 11522
  | 3343 => 11563
  | 3373 => 11667
  | 3433 => 11877
  | 3461 => 11971
  | 3463 => 11978
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through3499 {s : ℕ}
    (hs : s ∈ [3329, 3331, 3343, 3373, 3433, 3461, 3463]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough3499 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough3499 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through3499
#print axioms terminal_residue_of_retained_eleven_half_through3499

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3499
