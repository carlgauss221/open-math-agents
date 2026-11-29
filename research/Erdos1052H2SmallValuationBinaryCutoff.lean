import Erdos1052H2BinarySupplierPrimeIndex
import Erdos1052H2ThreeDivisibilityIndex18432
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2SmallValuationBinaryCutoff

open OMA.Erdos1052H2BinarySupplierPrimeIndex (four_times_index_dvd_predecessor_of_binary_supplier)
open OMA.Erdos1052H2ThreeDivisibilityIndex18432 (valuation_choices_below_110592_of_three_dvd)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

private def testedModulus (p j : ℕ) : ℕ := 4 * p * j + 1

private def testedResidue (p j : ℕ) : ℕ :=
  let q := testedModulus p j
  (squarePower q 4 16 (3 * p) + 1) % q

private def blockGood (p block : ℕ) : Bool :=
  (List.range 64).all fun i => decide (testedResidue p (64 * block + i + 1) ≠ 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem rows_12979 :
    ∀ b ∈ List.range 128, blockGood 12979 b = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem rows_13873 :
    ∀ b ∈ List.range 128, blockGood 13873 b = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem rows_17827 :
    ∀ b ∈ List.range 128, blockGood 17827 b = true := by decide

private theorem checked_residue {p j : ℕ} (hp : p = 12979 ∨ p = 13873 ∨ p = 17827)
    (hj : 0 < j) (hjhi : j ≤ 8192) : testedResidue p j ≠ 0 := by
  let b := (j - 1) / 64
  let i := (j - 1) % 64
  have hb : b < 128 := by dsimp [b]; omega
  have hi : i < 64 := Nat.mod_lt _ (by decide)
  have hjEq : 64 * b + i + 1 = j := by dsimp [b, i]; omega
  have hBlock : blockGood p b = true := by
    rcases hp with rfl | rfl | rfl
    · exact rows_12979 b (List.mem_range.mpr hb)
    · exact rows_13873 b (List.mem_range.mpr hb)
    · exact rows_17827 b (List.mem_range.mpr hb)
  have hEntry := (List.all_eq_true.mp hBlock) i (List.mem_range.mpr hi)
  exact of_decide_eq_true (by simpa only [hjEq] using hEntry)

private theorem checked_not_dvd {p j : ℕ} (hp : p = 12979 ∨ p = 13873 ∨ p = 17827)
    (hj : 0 < j) (hjhi : j ≤ 8192) : ¬ testedModulus p j ∣ 2 ^ (6 * p) + 1 := by
  intro hd
  have hExp : 3 * p < 2 ^ 16 := by rcases hp with rfl | rfl | rfl <;> decide
  have hEq : (2 : ℕ) ^ (6 * p) = 4 ^ (3 * p) := by
    rw [show 6 * p = 2 * (3 * p) by omega, pow_mul]
    rfl
  rw [hEq] at hd
  have hmod := ((squarePower_modEq (testedModulus p j) 4 16 (3 * p) hExp).add_right 1).trans
    (Nat.modEq_zero_iff_dvd.mpr hd)
  exact checked_residue hp hj hjhi (by simpa only [testedResidue, Nat.ModEq, Nat.zero_mod] using hmod)

/-- The checked small moduli cannot be prime suppliers at the remaining exponent. -/
theorem cutoff_of_prime_index {p q : ℕ} (hp : p = 12979 ∨ p = 13873 ∨ p = 17827)
    (hq : q.Prime) (hd : q ∣ 2 ^ (6 * p) + 1) :
    q = 5 ∨ q = 13 ∨ 4 * p * 8193 + 1 ≤ q := by
  have hpPrime : p.Prime := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hpOdd : Odd p := by rcases hp with rfl | rfl | rfl <;> decide
  rcases four_times_index_dvd_predecessor_of_binary_supplier hpPrime hpOdd hq hd with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right
  right
  obtain ⟨j, hj⟩ := h
  have hq2 := hq.two_le
  have hjpos : 0 < j := by
    by_contra! hj0
    have hzero : j = 0 := by omega
    simp [hzero] at hj
    omega
  have hqEq : q = testedModulus p j := by simp only [testedModulus]; omega
  by_contra! hlt
  have hjhi : j ≤ 8192 := by rcases hp with rfl | rfl | rfl <;> omega
  exact checked_not_dvd hp hjpos hjhi (hqEq ▸ hd)

/-- On the unitary-perfect integer itself, no binary prime supplier other
than 5 or 13 lies below 425347789 in the narrow three-divisible window. -/
theorem binary_prime_cutoff_of_three_dvd_lt_110592 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 110592)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 425347789 ≤ q := by
  rcases valuation_choices_below_110592_of_three_dvd h hZ hS h4 hm h3 hlt with he | he | he
  · have hIndex : padicValNat 2 n = 6 * 12979 := he
    rw [hIndex] at hd
    exact cutoff_of_prime_index (p := 12979) (Or.inl rfl) hq hd
  · have hIndex : padicValNat 2 n = 6 * 13873 := he
    rw [hIndex] at hd
    rcases cutoff_of_prime_index (p := 13873) (Or.inr (Or.inl rfl)) hq hd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((by decide : 425347789 ≤ 4 * 13873 * 8193 + 1).trans h))

  · have hIndex : padicValNat 2 n = 6 * 17827 := he
    rw [hIndex] at hd
    rcases cutoff_of_prime_index (p := 17827) (Or.inr (Or.inr rfl)) hq hd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((by decide : 425347789 ≤ 4 * 17827 * 8193 + 1).trans h))

end OMA.Erdos1052H2SmallValuationBinaryCutoff
