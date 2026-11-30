import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NearElevenBlocks

/-- Three factors of the normalized eleven seed, with size and residue bounds
for the successors of their prime representatives. -/
structure NearElevenBlocks (e : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  prod_eq : [a,b,c].prod = (1 + 11 ^ e) / 122
  large : ∀ (v : ℕ), v ∈ [a,b,c] → 10 ^ 266 < v
  bound : ∀ (v : ℕ), v ∈ [a,b,c] → v ≤ 11 ^ (e - 751)
  residue : ∀ (v : ℕ), v ∈ [a,b,c] → ∃ k l : ℕ, 1 ≤ k ∧ k ≤ 122 ∧ 1 ≤ l ∧ l ≤ 122 ∧
    Nat.ModEq (11 ^ 382) (k * v) l

end OMA.Erdos1052Z11NearElevenBlocks
