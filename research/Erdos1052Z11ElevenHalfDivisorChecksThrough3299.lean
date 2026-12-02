import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3299

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 13200

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(3109, 12437), (3119, 24953), (3121, 1098593),
   (3137, 6198713), (3163, 41769100879001), (3167, 507758777),
   (3181, 55741442429729117), (3187, 16534157), (3203, 115309),
   (3209, 218213), (3217, 347437), (3221, 1562609505613753),
   (3229, 38749), (3251, 1218968953), (3257, 6214357),
   (3259, 13037), (3271, 469388501), (3299, 22574172869)]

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
  decide (s ∈ [3169, 3191, 3253] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 56).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 3100 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 3100 through 3299
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through3299 {s : ℕ}
    (hLo : 3100 ≤ s) (hHi : s < 3300) (hPrime : s.Prime) :
    s ∈ [3169, 3191, 3253] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 3100 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough3299 : ℕ → ℕ
  | 3169 => 10961
  | 3191 => 11037
  | 3253 => 11253
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through3299 {s : ℕ}
    (hs : s ∈ [3169, 3191, 3253]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough3299 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough3299 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through3299
#print axioms terminal_residue_of_retained_eleven_half_through3299

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3299
