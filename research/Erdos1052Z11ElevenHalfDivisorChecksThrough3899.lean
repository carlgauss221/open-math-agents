import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3899

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 15600

private def elevenDivisorRows : List (ℕ × ℕ) :=
  [(3701, 621769), (3709, 148361), (3719, 29753),
   (3727, 91056672368017), (3733, 1537997), (3739, 14957),
   (3761, 1595830251600271781), (3767, 2794453209525209), (3769, 15077),
   (3779, 13158187014233773), (3793, 3914377), (3797, 806118289),
   (3803, 228181), (3821, 213977), (3823, 61169),
   (3833, 863261743901), (3847, 323149), (3851, 30809),
   (3853, 15413), (3863, 865313), (3877, 85231969),
   (3881, 51819113), (3889, 9582497)]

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
  decide (s ∈ [] ∨
    s ∈ elevenDivisorRows.map Prod.fst) ||
    (List.range' 2 61).any (fun d => s % d == 0)

private theorem eleven_half_indices_checked :
    (List.range' 3700 200).all coveredHalfIndex = true := by
  decide +kernel

/-- Apart from the retained cases, every prime half-index from 3700 through 3899
has a normalized eleven seed divisor below the exterior floor. -/
theorem eleven_half_has_small_divisor_through3899 {s : ℕ}
    (hLo : 3700 ≤ s) (hHi : s < 3900) (hPrime : s.Prime) :
    s ∈ [] ∨
      ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (1 + 11 ^ (2 * s)) / 122 := by
  have hIndex : s ∈ List.range' 3700 200 := List.mem_range'_1.mpr ⟨hLo, hHi⟩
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
def terminalWeightCutForHalfThrough3899 : ℕ → ℕ
  | _ => 0

/-- In each retained case, the normalized eleven seed admits the terminal residue cut. -/
theorem terminal_residue_of_retained_eleven_half_through3899 {s : ℕ}
    (hs : s ∈ []) :
    let M : ℕ := 2 ^ terminalWeightCutForHalfThrough3899 s
    let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
    ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let M : ℕ := 2 ^ terminalWeightCutForHalfThrough3899 s
  let Y : ℕ := (1 + 11 ^ (2 * s)) / 122
  change ∃ B : ℕ, 5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M
  refine ⟨(Y + M - 5) / (M - 4), ?_⟩
  exact (List.not_mem_nil hs).elim

#print axioms eleven_half_has_small_divisor_through3899
#print axioms terminal_residue_of_retained_eleven_half_through3899

end OMA.Erdos1052Z11ElevenHalfDivisorChecksThrough3899
