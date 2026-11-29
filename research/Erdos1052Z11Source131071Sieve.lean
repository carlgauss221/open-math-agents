import Erdos1052H2Z229

namespace OMA.Erdos1052Z11Source131071

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

/-- Envelope of a cofactor below 1783 in the 862117/58321 configuration. -/
def cofactorEnvelope : ℕ := 2 ^ 10 * 11 ^ 3 * 127

private def witness : ℕ → ℕ
  | 1 => 11
  | 2 => 3
  | 4 => 13
  | 8 => 3
  | 11 => 3
  | 22 => 61
  | 32 => 3
  | 44 => 3
  | 64 => 71
  | 88 => 5
  | 121 => 13
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 254 => 3
  | 352 => 683
  | 484 => 59
  | 508 => 5
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1016 => 3
  | 1024 => 11
  | 1331 => 3
  | 1397 => 3
  | 1408 => 5
  | _ => 0

private def goodCell (k : ℕ) : Bool :=
  let p := 262142 * k - 1
  let d := witness k
  if k < 1783 ∧ k ∣ cofactorEnvelope ∧ k ≠ 16 ∧ k ≠ 127 ∧ k ≠ 256 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def block (j : ℕ) : Bool :=
  (List.range 256).all (fun k => goodCell (256 * j + k))

private theorem block0 : block 0 = true := by decide +kernel
private theorem block1 : block 1 = true := by decide +kernel
private theorem block2 : block 2 = true := by decide +kernel
private theorem block3 : block 3 = true := by decide +kernel
private theorem block4 : block 4 = true := by decide +kernel
private theorem block5 : block 5 = true := by decide +kernel
private theorem block6 : block 6 = true := by decide +kernel

private theorem checkedCell {k : ℕ} (hk : k < 1783) : goodCell k = true := by
  have cases : k / 256 = 0 ∨ k / 256 = 1 ∨ k / 256 = 2 ∨ k / 256 = 3 ∨
      k / 256 = 4 ∨ k / 256 = 5 ∨ k / 256 = 6 := by omega
  have step {j : ℕ} (hj : block j = true) (h : k / 256 = j) : goodCell k = true := by
    have hmod : k % 256 ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hvalue := List.all_eq_true.mp hj (k % 256) hmod
    have hk' : 256 * j + k % 256 = k := by rw [← h]; exact Nat.div_add_mod _ _
    simpa only [hk'] using hvalue
  rcases cases with h | h | h | h | h | h | h
  · exact step block0 h
  · exact step block1 h
  · exact step block2 h
  · exact step block3 h
  · exact step block4 h
  · exact step block5 h
  · exact step block6 h

/-- The finite arithmetic possibilities for a small source of 131071. -/
theorem checked_source {p k : ℕ} (hp : p.Prime) (hk : k < 1783)
    (heq : p + 1 = 262142 * k) (hd : k ∣ cofactorEnvelope) :
    p = 4194271 ∨ p = 33292033 ∨ p = 67108351 := by
  by_cases h16 : k = 16
  · exact Or.inl (by omega)
  by_cases h127 : k = 127
  · exact Or.inr (Or.inl (by omega))
  by_cases h256 : k = 256
  · exact Or.inr (Or.inr (by omega))
  have hpeq : 262142 * k - 1 = p := by omega
  have hcond : k < 1783 ∧ k ∣ cofactorEnvelope ∧ k ≠ 16 ∧ k ≠ 127 ∧ k ≠ 256 :=
    ⟨hk, hd, h16, h127, h256⟩
  have hcheck := checkedCell hk
  have hw : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [goodCell, if_pos hcond, hpeq] using hcheck)
  exact (Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 hp).elim

end OMA.Erdos1052Z11Source131071
