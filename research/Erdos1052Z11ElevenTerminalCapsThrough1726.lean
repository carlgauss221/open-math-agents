import Erdos1052Z11SixLargeElevenSupplier
import Erdos1052Z11ShortElevenChainResidue

namespace OMA.Erdos1052Z11ElevenTerminalCapsThrough1726

open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)

set_option exponentiation.threshold 5800 in
/-- A single size bound covers the three normalized eleven seeds. -/
theorem normalized_eleven_successor_bound_through_1726 {e : ℕ}
    (he : e = 1574 ∨ e = 1646 ∨ e = 1658) :
    (1 + 11 ^ e) / 122 + 1 ≤ (2 : ℕ) ^ 5730 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

set_option exponentiation.threshold 5800 in
/-- The residue bound controls the initial binary weight of a short chain
ending at a divisor of any of the three normalized eleven seeds. -/
theorem eleven_terminal_binary_weight_le_2900_through_1726 {r y e : ℕ}
    (he : e = 1574 ∨ e = 1646 ∨ e = 1658) (hy : y ∣ (1 + 11 ^ e) / 122)
    (hChain : ShortSuccessorChain r y) : padicValNat 2 (r + 1) ≤ 2900 := by
  by_contra! hHigh
  let Y := (1 + 11 ^ e) / 122
  let M := (2 : ℕ) ^ 2901
  let B := (2 : ℕ) ^ 2831
  have hPow : M ∣ r + 1 :=
    (pow_dvd_pow 2 (Nat.succ_le_of_lt hHigh)).trans pow_padicValNat_dvd
  have hNumeric : 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
    rcases he with rfl | rfl | rfl <;> decide +kernel
  exact no_terminal_of_chain_of_residue (by decide +kernel) hPow hNumeric.1
    hNumeric.2.1 hNumeric.2.2 hy hChain

/-- Each terminal group budget forces a binary half-index below 4463. -/
theorem binary_half_lt_4463_of_terminal_budget {s : ℕ}
    (h : 2 * s ≤ 954 + max (5730 + 3)
      (max (5730 + 2 + (s / 2 + 6)) (max (s + 2 + 2 + 2900) (2900 + 2 * (s / 2 + 6))))) :
    s < 4463 := by
  rw [Nat.add_comm 954, ← Nat.sub_le_iff_le_add] at h
  simp only [le_max_iff] at h
  rcases h with h | h | h | h <;> omega

#print axioms normalized_eleven_successor_bound_through_1726
#print axioms eleven_terminal_binary_weight_le_2900_through_1726
#print axioms binary_half_lt_4463_of_terminal_budget

end OMA.Erdos1052Z11ElevenTerminalCapsThrough1726
