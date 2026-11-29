import Erdos1052H2BinarySources172032

namespace OMA.Erdos1052H2TwoFurtherSimpleDivisors

open OMA.Erdos1052H2BinarySources172032 (two_large_simple_divisors_five_mod_eight)
open OMA.Erdos1052H2BinaryCutoff122880 (five_and_thirteen_simple_of_three_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem prime_divisor_three_mod_four (a : ℕ) (ha : a % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p % 4 = 3 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    obtain ⟨p, hp, hD⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two hp2
    have hCases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hCases with hOne | hThree
    · obtain ⟨b, hEq⟩ := hD
      have hbPos : 0 < b := by
        by_contra! h
        have hb0 : b = 0 := by omega
        simp [hb0] at hEq
        omega
      have hbLt : b < a := by
        rw [hEq]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hbPos
      have hb : b % 4 = 3 := by
        rw [hEq, Nat.mul_mod, hOne, one_mul, Nat.mod_mod] at ha
        exact ha
      obtain ⟨q, hq, hqd, hq4⟩ := ih b hbLt hb
      exact ⟨q, hq, hqd.trans (hEq.symm ▸ dvd_mul_left b p), hq4⟩
    · exact ⟨p, hp, hD, hThree⟩

/-- The two large binary primes have distinct simple successors congruent
to three modulo four when the repeated prime is one modulo four.
The already assigned successors three and seven are excluded. -/
theorem two_simple_divisors_three_mod_four_besides_three_seven {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 172032) :
    ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧
      s ∣ n ∧ t ∣ n ∧ n.factorization s = 1 ∧ n.factorization t = 1 ∧
      s % 4 = 3 ∧ t % 4 = 3 ∧ s ≠ 3 ∧ s ≠ 7 ∧ t ≠ 3 ∧ t ≠ 7 := by
  have hZ' : z = 23 ∨ z = 41 ∨ z = 53 := Or.inr hZ
  have hz4 : z % 4 = 1 := by rcases hZ with rfl | rfl <;> decide
  obtain ⟨q, r, hqp, hrp, hqr, _, _, hqB, hrB, hq8, hr8, hqn, hrn, _, _⟩ :=
    two_large_simple_divisors_five_mod_eight h hZ' hS h4 hm h3 hlt
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨h65, _, _⟩ := five_and_thirteen_simple_of_three_dvd h hZ' hS h4 h3
  have h5P := F2 5 (by decide) (by decide) (by rcases hZ with rfl | rfl <;> decide)
    ((by decide : 5 ∣ 65).trans h65)
  have h13P := F2 13 (by decide) (by decide) (by rcases hZ with rfl | rfl <;> decide)
    ((by decide : 13 ∣ 65).trans h65)
  have mem_P (v : ℕ) (hv : v.Prime) (hd : v ∣ n) (hL : 10207256677 ≤ v) : v ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, ?_⟩, ?_⟩
    · exact Nat.mem_primeFactors.mpr ⟨hv, hd, h.2.ne'⟩
    · simp only [Finset.mem_singleton]
      rcases hZ with rfl | rfl <;> omega
  have hqP := mem_P q hqp hqn hqB
  have hrP := mem_P r hrp hrn hrB
  have child (v : ℕ) (hv : v ∈ P) (hv8 : v % 8 = 5) (hL : 10207256677 ≤ v) :
      ∃ p ∈ P, p % 4 = 3 ∧ p ∣ v + 1 ∧ p ≠ 3 ∧ p ≠ 7 := by
    obtain ⟨p, hp, hpd, hp4⟩ := prime_divisor_three_mod_four ((v + 1) / 2) (by omega)
    have hpD := hpd.trans (show (v + 1) / 2 ∣ v + 1 from ⟨2, by omega⟩)
    have hp2 : p ≠ 2 := by omega
    have hpz : p ∉ ({z} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      rintro rfl
      omega
    have hpP : p ∈ P := F1 p hp hp2 hpz v hv hpD
    refine ⟨p, hpP, hp4, hpD, ?_, ?_⟩
    · rintro rfl
      exact (by omega : (5 : ℕ) ≠ v) (F3 3 hp hp2 hpz 5 h5P v hv (by decide) hpD)
    · rintro rfl
      exact (by omega : (13 : ℕ) ≠ v) (F3 7 hp hp2 hpz 13 h13P v hv (by decide) hpD)
  obtain ⟨s, hsP, hs4, hsD, hs3, hs7⟩ := child q hqP hq8 hqB
  obtain ⟨t, htP, ht4, htD, ht3, ht7⟩ := child r hrP hr8 hrB
  have sN : s ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hsP).1
  have tN : t ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp htP).1
  have sNotZ : s ≠ z := by rintro rfl; omega
  have tNotZ : t ≠ z := by rintro rfl; omega
  have hst : s ≠ t := by
    rintro rfl
    exact hqr (F3 s (hP s hsP).1 (by omega) (by simpa using sNotZ) q hqP r hrP hsD htD)
  exact ⟨s, t, (hP s hsP).1, (hP t htP).1, hst,
    Nat.dvd_of_mem_primeFactors sN, Nat.dvd_of_mem_primeFactors tN,
    hs s sN (by omega) sNotZ, hs t tN (by omega) tNotZ, hs4, ht4, hs3, hs7, ht3, ht7⟩

end OMA.Erdos1052H2TwoFurtherSimpleDivisors
