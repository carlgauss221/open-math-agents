import Erdos1052Z11BinaryIndexSuccessor

namespace OMA.Erdos1052Z11BinaryIndexSecondSuccessor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)

/-- A prime supplied by a binary seed divisor cannot supply a simple prime twice. -/
theorem binary_not_dvd_of_squared_second_successor {n z j q r p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ d, d.Prime ∧ d ≠ 2 ∧ d ^ 2 ∣ n ↔ d = z)
    (hm4 : padicValNat 2 n % 4 = 2)
    (hj : Odd j) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hqSeed : q ∣ (2 : ℕ) ^ (2 * j) + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z) (hrSucc : r ∣ q + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hpSq : p * p ∣ r + 1) :
    ¬ j ∣ padicValNat 2 n := by
  intro hjDvd
  have hn := h.2.ne'
  obtain ⟨hzDvd,hSimple⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hz,hz2,_⟩ := (hS z).mpr rfl
  have hzP := Nat.mem_primeFactors.mpr ⟨hz,hzDvd,hn⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzP hz2 hSimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK (d : ℕ) (hd : d.Prime) (hdDvd : d ∣ z ^ n.factorization z) :
      d ∈ ({z} : Finset ℕ) :=
    Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hd hz).mp (hd.dvd_of_dvd_pow hdDvd))
  obtain ⟨successor,seed,_,_,_,successor_square,_⟩ := facts hP hK E
  have hqP := seed q hq hq2 (by simpa only [Finset.mem_singleton] using hqz)
    (hqSeed.trans (binary_seed_dvd_of_odd_index hm4 hj hjDvd))
  have hrP := successor r hr hr2 (by simpa only [Finset.mem_singleton] using hrz) q hqP hrSucc
  exact successor_square p hp hp2 (by simpa only [Finset.mem_singleton] using hpz) r hrP hpSq

end OMA.Erdos1052Z11BinaryIndexSecondSuccessor
