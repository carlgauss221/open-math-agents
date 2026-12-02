import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6299

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 25200

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(6101, 1146989), (6113, 9145049), (6121, 73453),
   (6131, 931913), (6143, 363395309), (6151, 5528282921453),
   (6197, 347033), (6211, 45389989), (6217, 323657021),
   (6221, 635512477), (6229, 24917), (6247, 24989),
   (6257, 455659769), (6269, 50153), (6277, 2720627557),
   (6299, 298849757)]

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
  decide (s ∈ [6133, 6163, 6173, 6199, 6203, 6263, 6271, 6287] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 78).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 6100 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 6100 through 6299
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through6299 {s : ℕ}
    (hLo : 6100 ≤ s) (hHi : s < 6300) (hPrime : s.Prime) :
    s ∈ [6133, 6163, 6173, 6199, 6203, 6263, 6271, 6287] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 6100 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough6299 : ℕ → ℕ
  | 6133 => 21216
  | 6163 => 21319
  | 6173 => 21353
  | 6199 => 21444
  | 6203 => 21457
  | 6263 => 21665
  | 6271 => 21695
  | 6287 => 21748
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through6299 {s : ℕ}
    (hs : s ∈ [6133, 6163, 6173, 6199, 6203, 6263, 6271, 6287]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough6299 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough6299 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through6299
#print axioms terminal_residue_of_retained_eleven_half_through6299

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6299
