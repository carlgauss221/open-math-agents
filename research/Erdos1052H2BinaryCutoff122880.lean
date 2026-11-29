import Erdos1052H2ThreeDivisibleBinaryCutoff
import Erdos1052H2Index61041SourceCollision
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2BinaryCutoff122880

open OMA.Erdos1052H2BinarySupplierPrimeIndex (four_times_index_dvd_predecessor_of_binary_supplier)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private testedModulus testedResidue blockGood rows_of_groups from Erdos1052H2ThreeDivisibleBinaryCutoff

/-- In the repeated-prime branches, a large prime in the binary term at exponent
six times a prime has predecessor divisible by twelve times that index.
The successors of five and thirteen and the binary contribution rule out
the indicated residues modulo five, seven, and thirteen. -/
theorem binary_supplier_congruences_at_prime_index {n z p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = z)
    (h4 : padicValNat 2 n % 4 = 2)
    (hp : p.Prime) (hpMin : 14 ≤ p)
    (hIndex : padicValNat 2 n = 6 * p)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨
      (12 * p ∣ q - 1) ∧ q % 5 ≠ 4 ∧ q % 7 ≠ 6 ∧ q % 13 ≠ 12 := by
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hdIndex : q ∣ 2 ^ (6 * p) + 1 := by simpa only [hIndex] using hd
  rcases four_times_index_dvd_predecessor_of_binary_supplier hp hpOdd hq hdIndex with hq5 | hq13 | hq4p
  · exact Or.inl hq5
  · exact Or.inr (Or.inl hq13)
  have hq2 := hq.two_le
  have hqbound := Nat.le_of_dvd (show 0 < q - 1 by omega) hq4p
  have hqLarge : 53 < q := by omega
  have hqz : q ≠ z := by rcases hZ with rfl | rfl | rfl <;> omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨_, F2, F3, F4, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz hz7 E h4
  have hqP := F2 q hq (by omega) (by simpa using hqz) hd
  have h3Not : ¬ 3 ∣ q := fun hD =>
    (by omega : (3 : ℕ) ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hD)
  have h3plus : ¬ 3 ∣ q + 1 := fun hD => (by omega : q ≠ 5) (h3source q hqP hD)
  have hq3 : 3 ∣ q - 1 := by omega
  have hpCoprime : Nat.Coprime 3 p :=
    Nat.prime_three.coprime_iff_not_dvd.mpr fun hD =>
      (by omega : (3 : ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hD)
  have hc : Nat.Coprime 3 (4 * p) :=
    (by decide : Nat.Coprime 3 4).mul_right hpCoprime
  have hq12 := hc.mul_dvd_of_dvd_of_dvd hq3 hq4p
  rw [← Nat.mul_assoc, show (3 : ℕ) * 4 = 12 by decide] at hq12
  have h3half : 3 ∣ padicValNat 2 n / 2 := ⟨p, by omega⟩
  have h13D : 13 ∣ 2 ^ padicValNat 2 n + 1 :=
    (by decide : 13 ∣ 4 ^ (3 : ℕ) + 1).trans (pow_add_one_dvd_of_dvd_half h4 h3half)
  have h13z : (13 : ℕ) ∉ ({z} : Finset ℕ) := by
    rcases hZ with rfl | rfl | rfl <;> decide
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by
    rcases hZ with rfl | rfl | rfl <;> decide
  have h13P := F2 13 (by norm_num) (by decide) h13z h13D
  refine Or.inr (Or.inr ⟨hq12, fun hm5 => h5no q hqP (by omega), ?_, ?_⟩)
  · intro hm7
    exact (by omega : (13 : ℕ) ≠ q)
      (F3 7 (by norm_num) (by decide) h7z 13 h13P q hqP (by decide) (by omega))
  · intro hm13
    exact F4 13 (by norm_num) (by decide) h13z h13D q hqP (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20051_0 :
    ∀ r ∈ List.range 128, blockGood 20051 (128 * 0 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20051_1 :
    ∀ r ∈ List.range 128, blockGood 20051 (128 * 1 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20051_2 :
    ∀ r ∈ List.range 128, blockGood 20051 (128 * 2 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20051_3 :
    ∀ r ∈ List.range 128, blockGood 20051 (128 * 3 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20051_4 :
    ∀ r ∈ List.range 128, blockGood 20051 (128 * 4 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20051_5 :
    ∀ r ∈ List.range 128, blockGood 20051 (128 * 5 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20051_6 :
    ∀ r ∈ List.range 128, blockGood 20051 (128 * 6 + r) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem group_20051_7 :
    ∀ r ∈ List.range 128, blockGood 20051 (128 * 7 + r) = true := by decide

private theorem rows_20051 : ∀ b ∈ List.range 1024, blockGood 20051 b = true := by
  apply rows_of_groups
  intro g hg
  interval_cases g
  · exact group_20051_0
  · exact group_20051_1
  · exact group_20051_2
  · exact group_20051_3
  · exact group_20051_4
  · exact group_20051_5
  · exact group_20051_6
  · exact group_20051_7

private theorem checked_residue_20051 {j : ℕ} (hj : 0 < j) (hjhi : j ≤ 65536) :
    testedResidue 20051 j ≠ 0 := by
  let b := (j - 1) / 64
  let i := (j - 1) % 64
  have hb : b < 1024 := by dsimp [b]; omega
  have hi : i < 64 := Nat.mod_lt _ (by decide)
  have hjEq : 64 * b + i + 1 = j := by dsimp [b, i]; omega
  have hEntry := (List.all_eq_true.mp (rows_20051 b (List.mem_range.mpr hb)))
    i (List.mem_range.mpr hi)
  exact of_decide_eq_true (by simpa only [hjEq] using hEntry)

/-- The cutoff test at the index 20051 uses 65536 consecutive coefficients. -/
theorem cutoff_of_congruent_index_20051 {q : ℕ} (hq : 2 ≤ q)
    (hd : q ∣ 2 ^ (6 * 20051) + 1) (hPeriod : 12 * 20051 ∣ q - 1) :
    15768988645 ≤ q := by
  obtain ⟨j, hj⟩ := hPeriod
  have hjpos : 0 < j := by
    by_contra! hz
    have hz' : j = 0 := by omega
    simp [hz'] at hj
    omega
  have hqEq : q = testedModulus 20051 j := by simp only [testedModulus]; omega
  by_contra! hlt
  have hjhi : j ≤ 65536 := by omega
  have hPow (p : ℕ) : (2 : ℕ) ^ (6 * p) = 4 ^ (3 * p) := by
    rw [show 6 * p = 2 * (3 * p) by omega, pow_mul]
    rfl
  rw [hqEq, hPow] at hd
  have hmod := ((squarePower_modEq (testedModulus 20051 j) 4 16 (3 * 20051)
    (by decide)).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd)
  exact checked_residue_20051 hjpos hjhi
    (by simpa only [testedResidue, Nat.ModEq, Nat.zero_mod] using hmod)

/-- Binary prime divisors at the fourth surviving valuation. -/
theorem binary_prime_cutoff_at_120306 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : padicValNat 2 n = 120306)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 15768988645 ≤ q := by
  have hm' : padicValNat 2 n = 6 * 20051 := hm
  rcases binary_supplier_congruences_at_prime_index h hZ hS h4
    (p := 20051) (by norm_num) (by decide) hm' hq hd with h5 | h13 | ⟨h12, _⟩
  · exact Or.inl h5
  · exact Or.inr (Or.inl h13)
  exact Or.inr (Or.inr (cutoff_of_congruent_index_20051 hq.two_le (hm' ▸ hd) h12))

/-- All four candidates retain the same lower bound as the first three. -/
theorem binary_prime_cutoff_of_three_dvd_lt_122880 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 122880)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 10207256677 ≤ q := by
  by_cases he : padicValNat 2 n = 120306
  · rcases binary_prime_cutoff_at_120306 h hZ hS h4 he hq hd with h5 | h13 | hb
    · exact Or.inl h5
    · exact Or.inr (Or.inl h13)
    · exact Or.inr (Or.inr (by omega))
  have hcases := Erdos1052H2Index61041SourceCollision.valuation_choices_below_122880_of_three_dvd
    h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hlt' : padicValNat 2 n < 110592 := by omega
  exact Erdos1052H2ThreeDivisibleBinaryCutoff.binary_prime_cutoff_of_three_dvd_lt_110592
    h hZ hS h4 hm h3 hlt' hq hd

/-- Five and thirteen occur once in the binary term whenever three divides
the valuation in these branches. -/
theorem five_and_thirteen_simple_of_three_dvd {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (h3 : 3 ∣ padicValNat 2 n) :
    let B := 2 ^ padicValNat 2 n + 1
    65 ∣ B ∧ (¬ 25 ∣ B) ∧ ¬ 169 ∣ B := by
  dsimp only
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨_, _, _, _, F5, _, _, _⟩ := facts hP hK E
  have h3half : 3 ∣ padicValNat 2 n / 2 := by omega
  have h65D : 65 ∣ 2 ^ padicValNat 2 n + 1 :=
    (by decide : 65 ∣ 4 ^ (3 : ℕ) + 1).trans (pow_add_one_dvd_of_dvd_half h4 h3half)
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rcases hZ with rfl | rfl | rfl <;> decide
  have h13z : (13 : ℕ) ∉ ({z} : Finset ℕ) := by rcases hZ with rfl | rfl | rfl <;> decide
  exact ⟨h65D, F5 5 (by norm_num) (by decide) h5z, F5 13 (by norm_num) (by decide) h13z⟩

end OMA.Erdos1052H2BinaryCutoff122880
