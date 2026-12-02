import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4299

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 17200

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(4127, 4110493), (4133, 132257), (4139, 25628689),
   (4153, 138148731013), (4157, 14590959787676260661), (4211, 505321),
   (4217, 163087284868213), (4219, 731037080131776373), (4241, 1989520957),
   (4243, 33648907837), (4259, 971053), (4261, 28071469),
   (4271, 183262442677), (4273, 17093), (4283, 102793),
   (4297, 17189)]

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
  decide (s ∈ [4111, 4129, 4159, 4177, 4201, 4229, 4231, 4253, 4289] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 64).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 4100 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 4100 through 4299
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through4299 {s : ℕ}
    (hLo : 4100 ≤ s) (hHi : s < 4300) (hPrime : s.Prime) :
    s ∈ [4111, 4129, 4159, 4177, 4201, 4229, 4231, 4253, 4289] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 4100 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough4299 : ℕ → ℕ
  | 4111 => 14221
  | 4129 => 14283
  | 4159 => 14386
  | 4177 => 14450
  | 4201 => 14532
  | 4229 => 14631
  | 4231 => 14637
  | 4253 => 14711
  | 4289 => 14836
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through4299 {s : ℕ}
    (hs : s ∈ [4111, 4129, 4159, 4177, 4201, 4229, 4231, 4253, 4289]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough4299 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough4299 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through4299
#print axioms terminal_residue_of_retained_eleven_half_through4299

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough4299
