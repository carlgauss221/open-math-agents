import Erdos1052H2BinaryCutoff184320
import Erdos1052H2ThreeDivisibilityIndex32768

namespace OMA.Erdos1052H2BinaryCutoff196608

open OMA.Erdos1052H2BinaryCutoff122880 (binary_supplier_congruences_at_prime_index)
open OMA.Erdos1052H2BinaryCutoff184320 (binary_prime_cutoff_of_three_dvd_lt_184320)
open OMA.Erdos1052H2ThreeDivisibilityIndex32768 (valuation_choices_below_196608_of_three_dvd)

private def newIndices : List ℕ := [30931, 31513, 32003, 32057, 32497]

private def rowGood (p N j : ℕ) : Bool :=
  let q := 12 * p * j + 1
  decide (j > (10207256677 - 2) / (12 * p) ∨ q % 5 = 4 ∨ q % 7 = 6 ∨ q % 13 = 12 ∨ N % q ≠ 0)

private def blockGood (p block : ℕ) : Bool :=
  let N := 2 ^ (6 * p) + 1
  (List.range 64).all fun i => rowGood p N (64 * block + i + 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_30931_0 :
    ∀ r ∈ List.range 64, blockGood 30931 (64 * 0 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_30931_1 :
    ∀ r ∈ List.range 64, blockGood 30931 (64 * 1 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_30931_2 :
    ∀ r ∈ List.range 64, blockGood 30931 (64 * 2 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_30931_3 :
    ∀ r ∈ List.range 64, blockGood 30931 (64 * 3 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_30931_4 :
    ∀ r ∈ List.range 64, blockGood 30931 (64 * 4 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_30931_5 :
    ∀ r ∈ List.range 64, blockGood 30931 (64 * 5 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_30931_6 :
    ∀ r ∈ List.range 64, blockGood 30931 (64 * 6 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_31513_0 :
    ∀ r ∈ List.range 64, blockGood 31513 (64 * 0 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_31513_1 :
    ∀ r ∈ List.range 64, blockGood 31513 (64 * 1 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_31513_2 :
    ∀ r ∈ List.range 64, blockGood 31513 (64 * 2 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_31513_3 :
    ∀ r ∈ List.range 64, blockGood 31513 (64 * 3 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_31513_4 :
    ∀ r ∈ List.range 64, blockGood 31513 (64 * 4 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_31513_5 :
    ∀ r ∈ List.range 64, blockGood 31513 (64 * 5 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_31513_6 :
    ∀ r ∈ List.range 64, blockGood 31513 (64 * 6 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32003_0 :
    ∀ r ∈ List.range 64, blockGood 32003 (64 * 0 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32003_1 :
    ∀ r ∈ List.range 64, blockGood 32003 (64 * 1 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32003_2 :
    ∀ r ∈ List.range 64, blockGood 32003 (64 * 2 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32003_3 :
    ∀ r ∈ List.range 64, blockGood 32003 (64 * 3 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32003_4 :
    ∀ r ∈ List.range 64, blockGood 32003 (64 * 4 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32003_5 :
    ∀ r ∈ List.range 64, blockGood 32003 (64 * 5 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32003_6 :
    ∀ r ∈ List.range 64, blockGood 32003 (64 * 6 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32057_0 :
    ∀ r ∈ List.range 64, blockGood 32057 (64 * 0 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32057_1 :
    ∀ r ∈ List.range 64, blockGood 32057 (64 * 1 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32057_2 :
    ∀ r ∈ List.range 64, blockGood 32057 (64 * 2 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32057_3 :
    ∀ r ∈ List.range 64, blockGood 32057 (64 * 3 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32057_4 :
    ∀ r ∈ List.range 64, blockGood 32057 (64 * 4 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32057_5 :
    ∀ r ∈ List.range 64, blockGood 32057 (64 * 5 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32057_6 :
    ∀ r ∈ List.range 64, blockGood 32057 (64 * 6 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32497_0 :
    ∀ r ∈ List.range 64, blockGood 32497 (64 * 0 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32497_1 :
    ∀ r ∈ List.range 64, blockGood 32497 (64 * 1 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32497_2 :
    ∀ r ∈ List.range 64, blockGood 32497 (64 * 2 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32497_3 :
    ∀ r ∈ List.range 64, blockGood 32497 (64 * 3 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32497_4 :
    ∀ r ∈ List.range 64, blockGood 32497 (64 * 4 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32497_5 :
    ∀ r ∈ List.range 64, blockGood 32497 (64 * 5 + r) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rows_32497_6 :
    ∀ r ∈ List.range 64, blockGood 32497 (64 * 6 + r) = true := by decide +kernel

private theorem checked_blocks {p : ℕ} (hp : p ∈ newIndices) {b : ℕ} (hb : b < 448) :
    blockGood p b = true := by
  let g := b / 64
  let r := b % 64
  have hg : g < 7 := by dsimp [g]; omega
  have hr : r ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have heq : 64 * g + r = b := by dsimp [g, r]; omega
  rw [← heq]
  simp only [newIndices, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · interval_cases g
    · exact rows_30931_0 r hr
    · exact rows_30931_1 r hr
    · exact rows_30931_2 r hr
    · exact rows_30931_3 r hr
    · exact rows_30931_4 r hr
    · exact rows_30931_5 r hr
    · exact rows_30931_6 r hr
  · interval_cases g
    · exact rows_31513_0 r hr
    · exact rows_31513_1 r hr
    · exact rows_31513_2 r hr
    · exact rows_31513_3 r hr
    · exact rows_31513_4 r hr
    · exact rows_31513_5 r hr
    · exact rows_31513_6 r hr
  · interval_cases g
    · exact rows_32003_0 r hr
    · exact rows_32003_1 r hr
    · exact rows_32003_2 r hr
    · exact rows_32003_3 r hr
    · exact rows_32003_4 r hr
    · exact rows_32003_5 r hr
    · exact rows_32003_6 r hr
  · interval_cases g
    · exact rows_32057_0 r hr
    · exact rows_32057_1 r hr
    · exact rows_32057_2 r hr
    · exact rows_32057_3 r hr
    · exact rows_32057_4 r hr
    · exact rows_32057_5 r hr
    · exact rows_32057_6 r hr
  · interval_cases g
    · exact rows_32497_0 r hr
    · exact rows_32497_1 r hr
    · exact rows_32497_2 r hr
    · exact rows_32497_3 r hr
    · exact rows_32497_4 r hr
    · exact rows_32497_5 r hr
    · exact rows_32497_6 r hr

/-- The finite modular computation rules out eligible primes below the cutoff
at the five new indices. -/
theorem cutoff_of_new_index_congruences {p q : ℕ} (hp : p ∈ newIndices)
    (hq : 2 ≤ q) (hd : q ∣ 2 ^ (6 * p) + 1) (hPeriod : 12 * p ∣ q - 1)
    (h5 : q % 5 ≠ 4) (h7 : q % 7 ≠ 6) (h13 : q % 13 ≠ 12) :
    10207256677 ≤ q := by
  by_contra! hlt
  have hpCases := hp
  simp only [newIndices, List.mem_cons, List.not_mem_nil, or_false] at hpCases
  have hpPos : 0 < 12 * p := by rcases hpCases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpMax : (10207256677 - 2) / (12 * p) ≤ 28672 := by
    rcases hpCases with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨j, hj⟩ := hPeriod
  have heq : q = 12 * p * j + 1 := by omega
  have hjpos : 0 < j := by
    by_contra! hn
    have hj0 : j = 0 := by omega
    rw [hj0, mul_zero, zero_add] at heq
    omega
  have hjle : j ≤ (10207256677 - 2) / (12 * p) := by
    apply (Nat.le_div_iff_mul_le hpPos).mpr
    rw [Nat.mul_comm j]
    omega
  let b := (j - 1) / 64
  let i := (j - 1) % 64
  have hb : b < 448 := by dsimp [b]; omega
  have hi : i < 64 := Nat.mod_lt _ (by decide)
  have hjEq : 64 * b + i + 1 = j := by dsimp [b, i]; omega
  have hRows := checked_blocks hp hb
  simp only [blockGood] at hRows
  have hEntry := (List.all_eq_true.mp hRows) i (List.mem_range.mpr hi)
  rw [hjEq] at hEntry
  have hRow : j > (10207256677 - 2) / (12 * p) ∨
      q % 5 = 4 ∨ q % 7 = 6 ∨ q % 13 = 12 ∨ (2 ^ (6 * p) + 1) % q ≠ 0 := by
    rw [heq]
    exact of_decide_eq_true hEntry
  rcases hRow with h | h | h | h | h
  · exact (not_lt.mpr hjle) h
  · exact h5 h
  · exact h7 h
  · exact h13 h
  · exact h (Nat.mod_eq_zero_of_dvd hd)

set_option maxHeartbeats 1000000 in
/-- The common cutoff extends to the fourteen certified valuation choices. -/
theorem binary_prime_cutoff_of_three_dvd_lt_196608 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 196608)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 10207256677 ≤ q := by
  by_cases hs : padicValNat 2 n < 184320
  · exact binary_prime_cutoff_of_three_dvd_lt_184320 h hZ hS h4 hm h3 hs hq hd
  let p := padicValNat 2 n / 6
  have hIndex : padicValNat 2 n = 6 * p := by dsimp [p]; omega
  have hCases := valuation_choices_below_196608_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hCases
  have hNew : p ∈ newIndices := by
    simp only [newIndices, List.mem_cons, List.not_mem_nil, or_false]
    dsimp [p]
    omega
  have hNewCases := hNew
  simp only [newIndices, List.mem_cons, List.not_mem_nil, or_false] at hNewCases
  have hpPrime : p.Prime := by
    rcases hNewCases with he | he | he | he | he <;> rw [he] <;> norm_num
  have hpMin : 14 ≤ p := by
    rcases hNewCases with he | he | he | he | he <;> rw [he] <;> decide
  rcases binary_supplier_congruences_at_prime_index h hZ hS h4 hpPrime hpMin
    hIndex hq hd with hq5 | hq13 | ⟨hP, h5, h7, h13⟩
  · exact Or.inl hq5
  · exact Or.inr (Or.inl hq13)
  · exact Or.inr (Or.inr (cutoff_of_new_index_congruences
      hNew hq.two_le (hIndex ▸ hd) hP h5 h7 h13))

end OMA.Erdos1052H2BinaryCutoff196608
