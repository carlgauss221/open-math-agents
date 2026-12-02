import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2699

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 12000

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(2503, 373822699259617), (2521, 20000077422412933961), (2531, 17433529), (2543, 8274311681),
   (2549, 12280829404297), (2551, 11877457), (2579, 30949), (2591, 3420121),
   (2593, 1597289), (2647, 10589), (2659, 217846553), (2663, 31957),
   (2671, 1365127593536393), (2677, 10709), (2683, 10733), (2687, 268528033),
   (2689, 1364161969), (2693, 743269), (2699, 9423018701)]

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
  decide (s ∈ [2539, 2557, 2609, 2617, 2621, 2633, 2657] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 50).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 2500 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from seven retained cases, every prime half-index from 2500 through 2699
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through2699 {s : ℕ}
    (hLo : 2500 ≤ s) (hHi : s < 2700) (hPrime : s.Prime) :
    s ∈ [2539, 2557, 2609, 2617, 2621, 2633, 2657] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 2500 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough2699 : ℕ → ℕ
  | 2539 => 8782
  | 2557 => 8844
  | 2609 => 9024
  | 2617 => 9052
  | 2621 => 9066
  | 2633 => 9108
  | 2657 => 9190
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through2699 {s : ℕ}
    (hs : s ∈ [2539, 2557, 2609, 2617, 2621, 2633, 2657]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough2699 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough2699 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through2699
#print axioms terminal_residue_of_retained_eleven_half_through2699

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough2699
