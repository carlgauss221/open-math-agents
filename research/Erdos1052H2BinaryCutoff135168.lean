import Erdos1052H2BinaryCutoff122880
import Erdos1052H2ThreeDivisibilityIndex22528
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2BinaryCutoff135168

open OMA.Erdos1052H2BinaryCutoff122880
  (binary_supplier_congruences_at_prime_index binary_prime_cutoff_of_three_dvd_lt_122880)
open OMA.Erdos1052H2ThreeDivisibilityIndex22528 (valuation_choices_below_135168_of_three_dvd)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private testedModulus testedResidue blockGood rows_of_groups from Erdos1052H2ThreeDivisibleBinaryCutoff

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20563_0 :
    ∀ r ∈ List.range 128, blockGood 20563 (128 * 0 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20563_1 :
    ∀ r ∈ List.range 128, blockGood 20563 (128 * 1 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20563_2 :
    ∀ r ∈ List.range 128, blockGood 20563 (128 * 2 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20563_3 :
    ∀ r ∈ List.range 128, blockGood 20563 (128 * 3 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20563_4 :
    ∀ r ∈ List.range 128, blockGood 20563 (128 * 4 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20563_5 :
    ∀ r ∈ List.range 128, blockGood 20563 (128 * 5 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20563_6 :
    ∀ r ∈ List.range 128, blockGood 20563 (128 * 6 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20563_7 :
    ∀ r ∈ List.range 128, blockGood 20563 (128 * 7 + r) = true := by decide

private theorem rows_20563 : ∀ b ∈ List.range 1024, blockGood 20563 b = true := by
  apply rows_of_groups
  intro g hg
  interval_cases g
  · exact group_20563_0
  · exact group_20563_1
  · exact group_20563_2
  · exact group_20563_3
  · exact group_20563_4
  · exact group_20563_5
  · exact group_20563_6
  · exact group_20563_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_21617_0 :
    ∀ r ∈ List.range 128, blockGood 21617 (128 * 0 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_21617_1 :
    ∀ r ∈ List.range 128, blockGood 21617 (128 * 1 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_21617_2 :
    ∀ r ∈ List.range 128, blockGood 21617 (128 * 2 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_21617_3 :
    ∀ r ∈ List.range 128, blockGood 21617 (128 * 3 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_21617_4 :
    ∀ r ∈ List.range 128, blockGood 21617 (128 * 4 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_21617_5 :
    ∀ r ∈ List.range 128, blockGood 21617 (128 * 5 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_21617_6 :
    ∀ r ∈ List.range 128, blockGood 21617 (128 * 6 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_21617_7 :
    ∀ r ∈ List.range 128, blockGood 21617 (128 * 7 + r) = true := by decide

private theorem rows_21617 : ∀ b ∈ List.range 1024, blockGood 21617 b = true := by
  apply rows_of_groups
  intro g hg
  interval_cases g
  · exact group_21617_0
  · exact group_21617_1
  · exact group_21617_2
  · exact group_21617_3
  · exact group_21617_4
  · exact group_21617_5
  · exact group_21617_6
  · exact group_21617_7

private theorem checked_residue {p j : ℕ}
    (hRows : ∀ b ∈ List.range 1024, blockGood p b = true)
    (hj : 0 < j) (hjhi : j ≤ 65536) : testedResidue p j ≠ 0 := by
  let b := (j - 1) / 64
  let i := (j - 1) % 64
  have hb : b < 1024 := by dsimp [b]; omega
  have hi : i < 64 := Nat.mod_lt _ (by decide)
  have hjEq : 64 * b + i + 1 = j := by dsimp [b, i]; omega
  have hEntry := (List.all_eq_true.mp (hRows b (List.mem_range.mpr hb)))
    i (List.mem_range.mpr hi)
  exact of_decide_eq_true (by simpa only [hjEq] using hEntry)

/-- Nontrivial divisors in the required congruence class at the two new
indices are beyond the first 65536 coefficients. -/
theorem cutoff_of_congruent_new_index {p q : ℕ} (hp : p = 20563 ∨ p = 21617)
    (hq : 2 ≤ q) (hd : q ∣ 2 ^ (6 * p) + 1) (hPeriod : 12 * p ∣ q - 1) :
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
  rw [hqEq, hPow] at hd
  have hExp : 3 * p < 2 ^ (16 : ℕ) := by rcases hp with rfl | rfl <;> decide
  have hmod := ((squarePower_modEq (testedModulus p j) 4 16 (3 * p)
    hExp).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd)
  have hRows : ∀ b ∈ List.range 1024, blockGood p b = true := by
    rcases hp with rfl | rfl
    · exact rows_20563
    · exact rows_21617
  exact checked_residue hRows hjpos hjhi
    (by simpa only [testedResidue, Nat.ModEq, Nat.zero_mod] using hmod)

/-- Index-dependent binary cutoffs for the valuations 123378 and 129702. -/
theorem binary_prime_cutoff_at_new_index {n z p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (h4 : padicValNat 2 n % 4 = 2) (hp : p = 20563 ∨ p = 21617)
    (hm : padicValNat 2 n = 6 * p)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 12 * p * 65537 + 1 ≤ q := by
  have hpPrime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hpMin : 14 ≤ p := by rcases hp with rfl | rfl <;> decide
  rcases binary_supplier_congruences_at_prime_index h hZ hS h4 hpPrime hpMin
    hm hq hd with h5 | h13 | ⟨h12, _⟩
  · exact Or.inl h5
  · exact Or.inr (Or.inl h13)
  exact Or.inr (Or.inr (cutoff_of_congruent_new_index hp hq.two_le (hm ▸ hd) h12))

/-- The common binary cutoff holds for all six surviving valuations below 135168. -/
theorem binary_prime_cutoff_of_three_dvd_lt_135168 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 135168)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 10207256677 ≤ q := by
  by_cases hs : padicValNat 2 n < 122880
  · exact binary_prime_cutoff_of_three_dvd_lt_122880 h hZ hS h4 hm h3 hs hq hd
  have hcases := valuation_choices_below_135168_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hidx : ∃ p : ℕ, (p = 20563 ∨ p = 21617) ∧ padicValNat 2 n = 6 * p := by
    by_cases he : padicValNat 2 n = 123378
    · exact ⟨20563, Or.inl rfl, he⟩
    · exact ⟨21617, Or.inr rfl, by omega⟩
  obtain ⟨p, hp, hP⟩ := hidx
  rcases binary_prime_cutoff_at_new_index h hZ hS h4 hp hP hq hd with h5 | h13 | hB
  · exact Or.inl h5
  · exact Or.inr (Or.inl h13)
  · have hMin : 10207256677 ≤ 12 * p * 65537 + 1 := by rcases hp with rfl | rfl <;> decide
    exact Or.inr (Or.inr (hMin.trans hB))

end OMA.Erdos1052H2BinaryCutoff135168
