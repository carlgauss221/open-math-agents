import Erdos1052H2Z53Complete8191RequiresSmallExtra
import Erdos1052H2Z53Divisor1048573Complete8191
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private mem_prime_filter_of_dvd dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781

set_option maxHeartbeats 700000 in
/-- In the complete 8191 and 524287 branch, exactly one of the three
small extras is a prime divisor of n. -/
theorem unique_small_extra_prime_divisor_of_large_h2_complete_8191_524287 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h3 : 3 ∣ padicValNat 2 n / 2)
    (h20 : padicValNat 2 n % 20 ≠ 10)
    (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n) (hd13567 : 13567 ∣ n)
    (hd16381 : 16381 ∣ n) (hd524287 : 524287 ∣ n) :
    ∃! p : ℕ, p ∈ smallExtraComplete8191 ∧ p.Prime ∧ p ∣ n := by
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
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  have h13567 := mem_of_dvd 13567 (by norm_num) (by decide) (by decide) hd13567
  have h16381 := mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381
  have h524287 := mem_of_dvd 524287 (by norm_num) (by decide) (by decide) hd524287
  have hm := Nat.succ_le_of_lt ha
  have he5 : 5 ≤ n.factorization 53 := (by decide : 5 ≤ 32).trans he32
  have h1048573 := mem_1048573_of_complete_8191_524287 hP hzP E h4 hm he5
    h3 h127 h421 h3391 h8191 h13567 h16381 h524287
  obtain ⟨p, hpS, hp⟩ := exists_small_extra_of_complete_8191_1048573 hP hzP E
    h4 hm he32 h3 h20 h127 h421 h3391 h8191 h13567 h16381 h524287 h1048573
  refine ⟨p, ⟨hpS, (hP p hp).1, dvd_of_mem_prime_filter hp⟩, ?_⟩
  intro q hq
  obtain ⟨hqS, hqPrime, hqd⟩ := hq
  have hNotSpecial : ∀ r ∈ smallExtraComplete8191, r ≠ 2 ∧ r ≠ 53 := by decide
  have hqP := mem_of_dvd q hqPrime (hNotSpecial q hqS).1 (hNotSpecial q hqS).2 hqd
  exact (small_extra_cases_of_complete_8191_1048573 hP hzP E h4 hm he5
    h3 h127 h421 h3391 h8191 h13567 h16381 h524287 h1048573).2.1 q hqP p hp hqS hpS

end OMA.Erdos1052Z53With421.Branch8191
