import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5099

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 20400

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(4903, 588361), (4909, 137453), (4919, 82877240249),
   (4931, 98621), (4933, 59197), (4937, 6322344791713),
   (4943, 66433921), (4951, 776891117), (4957, 416389),
   (4967, 6476969), (4969, 907438781), (4973, 6186413),
   (4987, 19949), (4993, 19973), (4999, 19997),
   (5003, 1120673), (5011, 60133), (5023, 80369),
   (5039, 10702837), (5051, 101021), (5087, 2868070949)]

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
  decide (s ∈ [5009, 5021, 5059, 5077, 5081, 5099] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 70).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 4900 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 4900 through 5099
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through5099 {s : ℕ}
    (hLo : 4900 ≤ s) (hHi : s < 5100) (hPrime : s.Prime) :
    s ∈ [5009, 5021, 5059, 5077, 5081, 5099] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 4900 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough5099 : ℕ → ℕ
  | 5009 => 17327
  | 5021 => 17368
  | 5059 => 17500
  | 5077 => 17562
  | 5081 => 17577
  | 5099 => 17641
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through5099 {s : ℕ}
    (hs : s ∈ [5009, 5021, 5059, 5077, 5081, 5099]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5099 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough5099 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through5099
#print axioms terminal_residue_of_retained_eleven_half_through5099

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough5099
