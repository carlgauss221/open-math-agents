import Erdos1052H2BinarySupplierPrimeIndex
import Erdos1052H2ThreeDivisibilityIndex18432
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibleBinaryCutoff

open scoped BigOperators

open OMA.Erdos1052H2BinarySupplierPrimeIndex (four_times_index_dvd_predecessor_of_binary_supplier)
open OMA.Erdos1052H2ThreeDivisibilityIndex18432 (valuation_choices_below_110592_of_three_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

private def testedModulus (p j : ℕ) : ℕ := 12 * p * j + 1

private def testedResidue (p j : ℕ) : ℕ :=
  let q := testedModulus p j
  (squarePower q 4 16 (3 * p) + 1) % q

private def blockGood (p block : ℕ) : Bool :=
  (List.range 64).all fun i => decide (testedResidue p (64 * block + i + 1) ≠ 0)

private theorem rows_of_groups {p : ℕ}
    (hGroups : ∀ g < 8, ∀ r ∈ List.range 128, blockGood p (128*g+r) = true) :
    ∀ b ∈ List.range 1024, blockGood p b = true := by
  intro b hb
  let g := b / 128
  let r := b % 128
  have hB := List.mem_range.mp hb
  have hg : g < 8 := by dsimp [g]; omega
  have hr : r ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hbEq : 128*g+r = b := by dsimp [g,r]; omega
  simpa only [hbEq] using hGroups g hg r hr

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_12979_0 :
    ∀ r ∈ List.range 128, blockGood 12979 (128*0+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_12979_1 :
    ∀ r ∈ List.range 128, blockGood 12979 (128*1+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_12979_2 :
    ∀ r ∈ List.range 128, blockGood 12979 (128*2+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_12979_3 :
    ∀ r ∈ List.range 128, blockGood 12979 (128*3+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_12979_4 :
    ∀ r ∈ List.range 128, blockGood 12979 (128*4+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_12979_5 :
    ∀ r ∈ List.range 128, blockGood 12979 (128*5+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_12979_6 :
    ∀ r ∈ List.range 128, blockGood 12979 (128*6+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_12979_7 :
    ∀ r ∈ List.range 128, blockGood 12979 (128*7+r) = true := by decide

private theorem rows_12979 :
    ∀ b ∈ List.range 1024, blockGood 12979 b = true := by
  apply rows_of_groups
  intro g hg
  interval_cases g
  · exact group_12979_0
  · exact group_12979_1
  · exact group_12979_2
  · exact group_12979_3
  · exact group_12979_4
  · exact group_12979_5
  · exact group_12979_6
  · exact group_12979_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_13873_0 :
    ∀ r ∈ List.range 128, blockGood 13873 (128*0+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_13873_1 :
    ∀ r ∈ List.range 128, blockGood 13873 (128*1+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_13873_2 :
    ∀ r ∈ List.range 128, blockGood 13873 (128*2+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_13873_3 :
    ∀ r ∈ List.range 128, blockGood 13873 (128*3+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_13873_4 :
    ∀ r ∈ List.range 128, blockGood 13873 (128*4+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_13873_5 :
    ∀ r ∈ List.range 128, blockGood 13873 (128*5+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_13873_6 :
    ∀ r ∈ List.range 128, blockGood 13873 (128*6+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_13873_7 :
    ∀ r ∈ List.range 128, blockGood 13873 (128*7+r) = true := by decide

private theorem rows_13873 :
    ∀ b ∈ List.range 1024, blockGood 13873 b = true := by
  apply rows_of_groups
  intro g hg
  interval_cases g
  · exact group_13873_0
  · exact group_13873_1
  · exact group_13873_2
  · exact group_13873_3
  · exact group_13873_4
  · exact group_13873_5
  · exact group_13873_6
  · exact group_13873_7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_17827_0 :
    ∀ r ∈ List.range 128, blockGood 17827 (128*0+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_17827_1 :
    ∀ r ∈ List.range 128, blockGood 17827 (128*1+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_17827_2 :
    ∀ r ∈ List.range 128, blockGood 17827 (128*2+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_17827_3 :
    ∀ r ∈ List.range 128, blockGood 17827 (128*3+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_17827_4 :
    ∀ r ∈ List.range 128, blockGood 17827 (128*4+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_17827_5 :
    ∀ r ∈ List.range 128, blockGood 17827 (128*5+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_17827_6 :
    ∀ r ∈ List.range 128, blockGood 17827 (128*6+r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_17827_7 :
    ∀ r ∈ List.range 128, blockGood 17827 (128*7+r) = true := by decide

private theorem rows_17827 :
    ∀ b ∈ List.range 1024, blockGood 17827 b = true := by
  apply rows_of_groups
  intro g hg
  interval_cases g
  · exact group_17827_0
  · exact group_17827_1
  · exact group_17827_2
  · exact group_17827_3
  · exact group_17827_4
  · exact group_17827_5
  · exact group_17827_6
  · exact group_17827_7

private theorem checked_residue {p j : ℕ} (hp : p = 12979 ∨ p = 13873 ∨ p = 17827)
    (hj : 0 < j) (hjhi : j ≤ 65536) : testedResidue p j ≠ 0 := by
  let b := (j - 1) / 64
  let i := (j - 1) % 64
  have hb : b < 1024 := by dsimp [b]; omega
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
    (hj : 0 < j) (hjhi : j ≤ 65536) : ¬ testedModulus p j ∣ 2 ^ (6 * p) + 1 := by
  intro hd
  have hExp : 3 * p < 2 ^ 16 := by rcases hp with rfl | rfl | rfl <;> decide
  have hEq : (2 : ℕ) ^ (6 * p) = 4 ^ (3 * p) := by
    rw [show 6 * p = 2 * (3 * p) by omega, pow_mul]
    rfl
  rw [hEq] at hd
  have hmod := ((squarePower_modEq (testedModulus p j) 4 16 (3 * p) hExp).add_right 1).trans
    (Nat.modEq_zero_iff_dvd.mpr hd)
  exact checked_residue hp hj hjhi (by simpa only [testedResidue, Nat.ModEq, Nat.zero_mod] using hmod)

/-- For any of the three indices, a congruent divisor other than 1
is beyond the checked range. -/
theorem cutoff_of_congruent_index {p q : ℕ}
    (hp : p = 12979 ∨ p = 13873 ∨ p = 17827)
    (hq : 2 ≤ q) (hd : q ∣ 2 ^ (6 * p) + 1) (hPeriod : 12 * p ∣ q - 1) :
    12 * p * 65537 + 1 ≤ q := by
  obtain ⟨j,hj⟩ := hPeriod
  have hjpos : 0 < j := by
    by_contra! hz
    have hzero : j = 0 := by omega
    simp [hzero] at hj
    omega
  have hqEq : q = testedModulus p j := by simp only [testedModulus]; omega
  by_contra! hlt
  have hjhi : j ≤ 65536 := by rcases hp with rfl | rfl | rfl <;> omega
  exact checked_not_dvd hp hjpos hjhi (hqEq ▸ hd)

/-- Away from 5 and 13, the simple-source conditions strengthen the
binary congruence from 4p to 12p and exclude residue four modulo five. -/
theorem binary_supplier_congruences_at_index {n z p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = z)
    (h4 : padicValNat 2 n % 4 = 2)
    (hp : p = 12979 ∨ p = 13873 ∨ p = 17827)
    (hIndex : padicValNat 2 n = 6 * p)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ (12 * p ∣ q - 1) ∧ q % 5 ≠ 4 := by
  have hpPrime : p.Prime := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hpOdd : Odd p := by rcases hp with rfl | rfl | rfl <;> decide
  have hdIndex : q ∣ 2 ^ (6 * p) + 1 := by simpa only [hIndex] using hd
  rcases four_times_index_dvd_predecessor_of_binary_supplier hpPrime hpOdd hq hdIndex with h | h | hq4p
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have hq2 := hq.two_le
  have hqbound := Nat.le_of_dvd (show 0 < q - 1 by omega) hq4p
  have hqLarge : 53 < q := by rcases hp with rfl | rfl | rfl <;> omega
  have hqz : q ≠ z := by rcases hZ with rfl | rfl | rfl <;> omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨_, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz hz7 E h4
  have hqP := F2 q hq (by omega) (by simpa using hqz) hd
  have h3Not : ¬ 3 ∣ q := fun hD =>
    (by omega : (3 : ℕ) ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hD)
  have h3plus : ¬ 3 ∣ q + 1 := fun hD => (by omega : q ≠ 5) (h3source q hqP hD)
  have hq3 : 3 ∣ q - 1 := by omega
  have hc : Nat.Coprime 3 (4 * p) := by rcases hp with rfl | rfl | rfl <;> decide
  have hq12 := hc.mul_dvd_of_dvd_of_dvd hq3 hq4p
  rw [← Nat.mul_assoc, show (3 : ℕ) * 4 = 12 by decide] at hq12
  exact Or.inr (Or.inr ⟨hq12, fun hm5 => h5no q hqP (by omega)⟩)

/-- In the three-divisible window, binary primes other than 5 and 13
are at least 10207256677. -/
theorem binary_prime_cutoff_of_three_dvd_lt_110592 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 110592)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 10207256677 ≤ q := by
  have hIndexExists : ∃ p : ℕ, (p = 12979 ∨ p = 13873 ∨ p = 17827) ∧
      padicValNat 2 n = 6*p := by
    rcases valuation_choices_below_110592_of_three_dvd h hZ hS h4 hm h3 hlt with he | he | he
    · exact ⟨12979, Or.inl rfl, he⟩
    · exact ⟨13873, Or.inr (Or.inl rfl), he⟩
    · exact ⟨17827, Or.inr (Or.inr rfl), he⟩
  obtain ⟨p,hp,hIndex⟩ := hIndexExists
  rcases binary_supplier_congruences_at_index h hZ hS h4 hp hIndex hq hd with h | h | ⟨h12,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have hdIndex : q ∣ 2 ^ (6 * p) + 1 := by simpa only [hIndex] using hd
  have result := cutoff_of_congruent_index hp hq.two_le hdIndex h12
  have hmin : 10207256677 ≤ 12 * p * 65537 + 1 := by rcases hp with rfl | rfl | rfl <;> decide
  exact Or.inr (Or.inr (hmin.trans result))

end OMA.Erdos1052H2ThreeDivisibleBinaryCutoff
