import Erdos1052H2Z53Complete8191Requires1048573
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private mem_prime_filter_of_dvd dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781

set_option maxHeartbeats 500000 in
/-- The complete 8191 branch with 524287 forces 1048573 to divide the
unitary-perfect integer when three divides the half valuation. -/
theorem divisor_1048573_of_large_h2_complete_8191_524287 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h3 : 3 ∣ padicValNat 2 n / 2)
    (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n) (hd13567 : 13567 ∣ n)
    (hd16381 : 16381 ∣ n) (hd524287 : 524287 ∣ n) :
    1048573 ∣ n := by
  have hn : n ≠ 0 := h.2.ne'
  have hz : Nat.Prime 53 := by norm_num
  have h53square : (53 : ℕ) ^ 2 ∣ n := ((hS 53).mpr rfl).2.2
  have he2 : 2 ≤ n.factorization 53 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (k := 2) hz hn).mp h53square
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) : p ∈ P :=
    mem_prime_filter_of_dvd hn hp hp2 hp53 hd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53With421.divisors_of_large_h2 h hS he h4 ha).1
  exact dvd_of_mem_prime_filter
    (mem_1048573_of_complete_8191_524287 hP hzP E h4 (Nat.succ_le_of_lt ha)
      ((by decide : 5 ≤ 32).trans he32) h3 h127 h421
      (mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391)
      (mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191)
      (mem_of_dvd 13567 (by norm_num) (by decide) (by decide) hd13567)
      (mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381)
      (mem_of_dvd 524287 (by norm_num) (by decide) (by decide) hd524287))

end OMA.Erdos1052Z53With421.Branch8191
