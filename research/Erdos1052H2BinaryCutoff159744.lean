import Erdos1052H2SmallValuationSources147456
import Erdos1052H2ThreeDivisibilityIndex26624
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2BinaryCutoff159744

open OMA.Erdos1052H2BinaryCutoff122880 (binary_supplier_congruences_at_prime_index)
open OMA.Erdos1052H2SmallValuationSources147456 (binary_prime_cutoff_of_three_dvd_lt_147456)
open OMA.Erdos1052H2ThreeDivisibilityIndex26624 (valuation_choices_below_159744_of_three_dvd)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

private def testedModulus (p j : ℕ) := 12 * p * j + 1

private def rowGood (p j : ℕ) : Bool :=
  let q := testedModulus p j
  decide (q % 5 = 4 ∨ q % 7 = 6 ∨ q % 13 = 12 ∨
    (squarePower q 4 17 (3 * p) + 1) % q ≠ 0)

private def blockGood (p block : ℕ) : Bool :=
  (List.range 64).all fun i => rowGood p (64 * block + i + 1)

private theorem rows_of_groups {p : ℕ}
    (hGroups : ∀ g < 8, ∀ r ∈ List.range 128, blockGood p (128 * g + r) = true) :
    ∀ b ∈ List.range 1024, blockGood p b = true := by
  intro b hb
  let g := b / 128
  let r := b % 128
  have hB := List.mem_range.mp hb
  have hg : g < 8 := by dsimp [g]; omega
  have hr : r ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hbEq : 128 * g + r = b := by dsimp [g, r]; omega
  simpa only [hbEq] using hGroups g hg r hr

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_25097_0 :
    ∀ r ∈ List.range 128, blockGood 25097 (128 * 0 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_25097_1 :
    ∀ r ∈ List.range 128, blockGood 25097 (128 * 1 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_25097_2 :
    ∀ r ∈ List.range 128, blockGood 25097 (128 * 2 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_25097_3 :
    ∀ r ∈ List.range 128, blockGood 25097 (128 * 3 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_25097_4 :
    ∀ r ∈ List.range 128, blockGood 25097 (128 * 4 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_25097_5 :
    ∀ r ∈ List.range 128, blockGood 25097 (128 * 5 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_25097_6 :
    ∀ r ∈ List.range 128, blockGood 25097 (128 * 6 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_25097_7 :
    ∀ r ∈ List.range 128, blockGood 25097 (128 * 7 + r) = true := by decide

private theorem rows_25097 : ∀ b ∈ List.range 1024, blockGood 25097 b = true := by
  apply rows_of_groups
  intro g hg
  interval_cases g
  · exact group_25097_0
  · exact group_25097_1
  · exact group_25097_2
  · exact group_25097_3
  · exact group_25097_4
  · exact group_25097_5
  · exact group_25097_6
  · exact group_25097_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_26041_0 :
    ∀ r ∈ List.range 128, blockGood 26041 (128 * 0 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_26041_1 :
    ∀ r ∈ List.range 128, blockGood 26041 (128 * 1 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_26041_2 :
    ∀ r ∈ List.range 128, blockGood 26041 (128 * 2 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_26041_3 :
    ∀ r ∈ List.range 128, blockGood 26041 (128 * 3 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_26041_4 :
    ∀ r ∈ List.range 128, blockGood 26041 (128 * 4 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_26041_5 :
    ∀ r ∈ List.range 128, blockGood 26041 (128 * 5 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_26041_6 :
    ∀ r ∈ List.range 128, blockGood 26041 (128 * 6 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem group_26041_7 :
    ∀ r ∈ List.range 128, blockGood 26041 (128 * 7 + r) = true := by decide

private theorem rows_26041 : ∀ b ∈ List.range 1024, blockGood 26041 b = true := by
  apply rows_of_groups
  intro g hg
  interval_cases g
  · exact group_26041_0
  · exact group_26041_1
  · exact group_26041_2
  · exact group_26041_3
  · exact group_26041_4
  · exact group_26041_5
  · exact group_26041_6
  · exact group_26041_7

private theorem checked_row {p j : ℕ}
    (hRows : ∀ b ∈ List.range 1024, blockGood p b = true)
    (hj : 0 < j) (hjhi : j ≤ 65536) :
    let q := testedModulus p j
    q % 5 = 4 ∨ q % 7 = 6 ∨ q % 13 = 12 ∨
      (squarePower q 4 17 (3 * p) + 1) % q ≠ 0 := by
  let b := (j - 1) / 64
  let i := (j - 1) % 64
  have hb : b < 1024 := by dsimp [b]; omega
  have hi : i < 64 := Nat.mod_lt _ (by decide)
  have hjEq : 64 * b + i + 1 = j := by dsimp [b, i]; omega
  have hEntry := (List.all_eq_true.mp (hRows b (List.mem_range.mpr hb)))
    i (List.mem_range.mpr hi)
  exact of_decide_eq_true (by simpa only [rowGood, hjEq] using hEntry)

/-- A divisor in the admissible congruence classes at either new index
lies past the first 65536 coefficients. -/
theorem cutoff_of_new_index_congruences {p q : ℕ} (hp : p = 25097 ∨ p = 26041)
    (hq : 2 ≤ q) (hd : q ∣ 2 ^ (6 * p) + 1) (hPeriod : 12 * p ∣ q - 1)
    (h5 : q % 5 ≠ 4) (h7 : q % 7 ≠ 6) (h13 : q % 13 ≠ 12) :
    12 * p * 65537 + 1 ≤ q := by
  obtain ⟨j, hj⟩ := hPeriod
  have hjpos : 0 < j := by
    by_contra! hn
    have hz : j = 0 := by omega
    simp [hz] at hj
    omega
  have hqEq : q = testedModulus p j := by simp only [testedModulus]; omega
  by_contra! hlt
  have hjhi : j ≤ 65536 := by rcases hp with rfl | rfl <;> omega
  have hPow : (2 : ℕ) ^ (6 * p) = 4 ^ (3 * p) := by
    rw [show 6 * p = 2 * (3 * p) by omega, pow_mul]
    rfl
  rw [hPow] at hd
  have hExp : 3 * p < 2 ^ (17 : ℕ) := by rcases hp with rfl | rfl <;> decide
  have hMod := ((squarePower_modEq q 4 17 (3 * p) hExp).add_right 1).trans
    (Nat.modEq_zero_iff_dvd.mpr hd)
  have hRows : ∀ b ∈ List.range 1024, blockGood p b = true := by
    rcases hp with rfl | rfl
    · exact rows_25097
    · exact rows_26041
  rcases (show q % 5 = 4 ∨ q % 7 = 6 ∨ q % 13 = 12 ∨
      (squarePower q 4 17 (3 * p) + 1) % q ≠ 0 by
      rw [hqEq]
      exact checked_row hRows hjpos hjhi) with he | he | he | he
  · exact h5 he
  · exact h7 he
  · exact h13 he
  · exact he (by simpa only [Nat.ModEq, Nat.zero_mod] using hMod)

/-- Index-dependent binary cutoffs for the valuations 150582 and 156246. -/
theorem binary_prime_cutoff_at_new_index {n z p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (h4 : padicValNat 2 n % 4 = 2) (hp : p = 25097 ∨ p = 26041)
    (hm : padicValNat 2 n = 6 * p)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 12 * p * 65537 + 1 ≤ q := by
  have hpPrime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hpMin : 14 ≤ p := by rcases hp with rfl | rfl <;> decide
  rcases binary_supplier_congruences_at_prime_index h hZ hS h4 hpPrime hpMin
    hm hq hd with h5 | h13 | ⟨h12, h5, h7, h13⟩
  · exact Or.inl h5
  · exact Or.inr (Or.inl h13)
  exact Or.inr (Or.inr (cutoff_of_new_index_congruences hp hq.two_le (hm ▸ hd) h12 h5 h7 h13))

/-- The common binary cutoff holds for all eight valuations below 159744. -/
theorem binary_prime_cutoff_of_three_dvd_lt_159744 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 159744)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 10207256677 ≤ q := by
  by_cases hs : padicValNat 2 n < 147456
  · exact binary_prime_cutoff_of_three_dvd_lt_147456 h hZ hS h4 hm h3 hs hq hd
  have hcases := valuation_choices_below_159744_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hidx : ∃ p : ℕ, (p = 25097 ∨ p = 26041) ∧ padicValNat 2 n = 6 * p := by
    by_cases he : padicValNat 2 n = 150582
    · exact ⟨25097, Or.inl rfl, he⟩
    · exact ⟨26041, Or.inr rfl, by omega⟩
  obtain ⟨p, hp, hP⟩ := hidx
  rcases binary_prime_cutoff_at_new_index h hZ hS h4 hp hP hq hd with h5 | h13 | hB
  · exact Or.inl h5
  · exact Or.inr (Or.inl h13)
  · have hMin : 10207256677 ≤ 12 * p * 65537 + 1 := by rcases hp with rfl | rfl <;> decide
    exact Or.inr (Or.inr (hMin.trans hB))

end OMA.Erdos1052H2BinaryCutoff159744
