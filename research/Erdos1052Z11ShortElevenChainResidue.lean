import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11ShortElevenChainResidue

private theorem positive_successor_multiplier {x y : ℕ} (h : x ∣ y + 1) :
    ∃ k : ℕ, 0 < k ∧ y + 1 = x * k := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, Nat.pos_of_ne_zero fun hZero => ?_, hk⟩
  simp [hZero] at hk

private theorem add_two_successor_corrections {r q y k l : ℕ}
    (hq : q + 1 = r * k) (hy : y + 1 = q * l) :
    y + (l + 1) = r * (k * l) := calc
  _ = (y + 1) + l := by omega
  _ = q * l + l := by rw [hy]
  _ = (q + 1) * l := by rw [Nat.add_mul, Nat.one_mul]
  _ = (r * k) * l := by rw [hq]
  _ = _ := Nat.mul_assoc _ _ _

private theorem chain_multiplier {r y : ℕ}
    (hChain : (r < y ∧ r ∣ y + 1) ∨
      (∃ q : ℕ, r < q ∧ q < y ∧ r ∣ q + 1 ∧ q ∣ y + 1) ∨
      (∃ q s : ℕ, r < q ∧ q < s ∧ s < y ∧ r ∣ q + 1 ∧ q ∣ s + 1 ∧ s ∣ y + 1)) :
    ∃ K C : ℕ, 0 < K ∧ C ≤ 3 * K ∧ y + C = r * K := by
  rcases hChain with ⟨_, hry⟩ | ⟨q, _, _, hrq, hqy⟩ | ⟨q, s, _, _, _, hrq, hqs, hsy⟩
  · obtain ⟨k, hkPos, hy⟩ := positive_successor_multiplier hry
    exact ⟨k, 1, hkPos, by omega, hy⟩
  · obtain ⟨k, hkPos, hq⟩ := positive_successor_multiplier hrq
    obtain ⟨l, hlPos, hy⟩ := positive_successor_multiplier hqy
    have hKPos := Nat.mul_pos hkPos hlPos
    have hlLe : l ≤ k * l := Nat.le_mul_of_pos_left l hkPos
    exact ⟨k * l, l + 1, hKPos, by omega, add_two_successor_corrections hq hy⟩
  · obtain ⟨k, hkPos, hq⟩ := positive_successor_multiplier hrq
    obtain ⟨l, hlPos, hs⟩ := positive_successor_multiplier hqs
    obtain ⟨m, hmPos, hy⟩ := positive_successor_multiplier hsy
    have hMiddle := add_two_successor_corrections hq hs
    have hKPos := Nat.mul_pos (Nat.mul_pos hkPos hlPos) hmPos
    have hlmLe : l * m ≤ (k * l) * m := by
      simpa only [Nat.mul_assoc] using Nat.le_mul_of_pos_left (l * m) hkPos
    have hmLe : m ≤ l * m := Nat.le_mul_of_pos_left m hlPos
    refine ⟨(k * l) * m, l * m + m + 1, hKPos, by omega, ?_⟩
    calc
      _ = (y + 1) + (l + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ = s * m + (l + 1) * m := by rw [hy]
      _ = (s + (l + 1)) * m := (Nat.add_mul _ _ _).symm
      _ = (r * (k * l)) * m := by rw [hMiddle]
      _ = _ := Nat.mul_assoc _ _ _

private theorem no_terminal_of_residue {r y Y M B K C : ℕ}
    (hM : 5 ≤ M) (hrWeight : M ∣ r + 1) (hYPos : 0 < Y)
    (hYBound : Y ≤ (M - 4) * B) (hYResidue : Y % M + 4 * B < M)
    (hy : y ∣ Y) (hKPos : 0 < K) (hC : C ≤ 3 * K) (hChain : y + C = r * K) :
    False := by
  obtain ⟨d, hd⟩ := hy
  have hdPos : 0 < d := Nat.pos_of_ne_zero fun hZero => by
    simp only [hZero, Nat.mul_zero] at hd
    omega
  let H := d * K
  let correction := d * (C + K)
  have hMain : Y + d * C = r * H := calc
    _ = d * y + d * C := by rw [hd, Nat.mul_comm y d]
    _ = d * (y + C) := (Nat.mul_add _ _ _).symm
    _ = d * (r * K) := by rw [hChain]
    _ = _ := by dsimp only [H]; ac_rfl
  have hCBound : d * C ≤ 3 * H := calc
    _ ≤ d * (3 * K) := Nat.mul_le_mul_left d hC
    _ = _ := by dsimp only [H]; ac_rfl
  have hrLower : M ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hrWeight
  have hScale : ((M - 4) + 3) * H ≤ r * H :=
    Nat.mul_le_mul_right H (by omega)
  rw [Nat.add_mul, ← hMain] at hScale
  have hMul : (M - 4) * H ≤ Y := by omega
  have hH : H ≤ B := Nat.le_of_mul_le_mul_left (hMul.trans hYBound) (by omega)
  have hCorrectionEq : correction = d * C + H := by
    simp only [correction, H, Nat.mul_add]
  have hCorrection : correction ≤ 4 * B := by
    rw [hCorrectionEq]
    exact (by omega : d * C + H ≤ 4 * H).trans (Nat.mul_le_mul_left 4 hH)
  have hPos : 0 < correction := Nat.mul_pos hdPos (by omega)
  have hDivisible : M ∣ Y + correction := by
    rw [hCorrectionEq, ← Nat.add_assoc, hMain, ← Nat.add_one_mul]
    exact hrWeight.trans (dvd_mul_right (r + 1) H)
  have hNoCarry : Y % M + correction < M :=
    (Nat.add_le_add_left hCorrection _).trans_lt hYResidue
  have hCorrectionLt : correction < M := by omega
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hDivisible
  rw [Nat.add_mod, Nat.mod_eq_of_lt hCorrectionLt, Nat.mod_eq_of_lt hNoCarry] at hZero
  omega

/-- A small positive correction to the residue excludes a divisor at the
end of a chain of at most three successors. -/
theorem no_terminal_of_chain_of_residue {r y Y M B : ℕ}
    (hM : 5 ≤ M) (hrWeight : M ∣ r + 1) (hYPos : 0 < Y)
    (hYBound : Y ≤ (M - 4) * B) (hYResidue : Y % M + 4 * B < M) (hy : y ∣ Y)
    (hChain : (r < y ∧ r ∣ y + 1) ∨
      (∃ q : ℕ, r < q ∧ q < y ∧ r ∣ q + 1 ∧ q ∣ y + 1) ∨
      (∃ q s : ℕ, r < q ∧ q < s ∧ s < y ∧ r ∣ q + 1 ∧ q ∣ s + 1 ∧ s ∣ y + 1)) :
    False := by
  obtain ⟨K, C, hKPos, hC, hEq⟩ := chain_multiplier hChain
  exact no_terminal_of_residue hM hrWeight hYPos hYBound hYResidue hy hKPos hC hEq

set_option exponentiation.threshold 1600

/-- A short eleven seed cannot supply the end of a chain of at most three
successors when the initial binary valuation is at least 666. -/
theorem no_short_eleven_terminal_of_chain {r y e : ℕ}
    (hrWeight : (2 : ℕ) ^ 666 ∣ r + 1) (he : e = 382 ∨ e = 386)
    (hy : y ∣ (1 + 11 ^ e) / 122)
    (hChain : (r < y ∧ r ∣ y + 1) ∨
      (∃ q : ℕ, r < q ∧ q < y ∧ r ∣ q + 1 ∧ q ∣ y + 1) ∨
      (∃ q s : ℕ, r < q ∧ q < s ∧ s < y ∧ r ∣ q + 1 ∧ q ∣ s + 1 ∧ s ∣ y + 1)) :
    False := by
  let Y := (1 + 11 ^ e) / 122
  have hYPos : 0 < Y := by rcases he with rfl | rfl <;> decide +kernel
  have hYBound : Y ≤ ((2 : ℕ) ^ 666 - 4) * 2 ^ 663 := by
    rcases he with rfl | rfl <;> decide +kernel
  have hYResidue : Y % (2 ^ 666) + 4 * 2 ^ 663 < 2 ^ 666 := by
    rcases he with rfl | rfl <;> decide +kernel
  exact no_terminal_of_chain_of_residue (by decide +kernel) hrWeight hYPos hYBound hYResidue hy hChain

#print axioms no_terminal_of_chain_of_residue
#print axioms no_short_eleven_terminal_of_chain

end OMA.Erdos1052Z11ShortElevenChainResidue
