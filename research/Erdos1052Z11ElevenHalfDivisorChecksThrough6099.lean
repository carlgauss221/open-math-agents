import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6099

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 24400

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(5923, 1066141), (5927, 129012653381), (5939, 47513),
   (5953, 142873), (5981, 2512021), (5987, 19182349),
   (6007, 360421), (6011, 677126599033), (6037, 217333),
   (6047, 120941), (6053, 121222075129), (6079, 24317),
   (6089, 17545161229)]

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
  decide (s ∈ [5903, 6029, 6043, 6067, 6073, 6091] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 77).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 5900 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 5900 through 6099
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through6099 {s : ℕ}
    (hLo : 5900 ≤ s) (hHi : s < 6100) (hPrime : s.Prime) :
    s ∈ [5903, 6029, 6043, 6067, 6073, 6091] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 5900 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough6099 : ℕ → ℕ
  | 5903 => 20419
  | 6029 => 20855
  | 6043 => 20904
  | 6067 => 20987
  | 6073 => 21007
  | 6091 => 21070
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through6099 {s : ℕ}
    (hs : s ∈ [5903, 6029, 6043, 6067, 6073, 6091]) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough6099 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough6099 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms eleven_half_has_small_divisor_through6099
#print axioms terminal_residue_of_retained_eleven_half_through6099

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough6099
