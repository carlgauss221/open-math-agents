import Erdos1052Z11SourceAfter2704591
import Erdos1052Z11Source127Without1783
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source5409181

open scoped BigOperators
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open OMA.Erdos1052Z11SourceAfter2704591
  (core2704591 core5409181 further_prime_ge_of_5409181 excluded_primes_of_5409181)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_dvd from Erdos1052Z11Source127Without1783
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

private def envelope : ℕ := 2 ^ 11 * 11 ^ 3

private def witness : ℕ → ℕ
  | 4 => 7
  | 16 => 13
  | 64 => 11
  | 88 => 5
  | 121 => 41
  | _ => 3

private def cell (k : ℕ) : Bool :=
  if 2 ≤ k ∧ k ∣ envelope ∧ k ≠ 22 then
    let p := 10818362 * k - 1
    let d := witness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked : (List.range 128).all cell = true := by decide +kernel

/-- With 5409181 present, every simple source is 238003963
or at least 1384750335. -/
theorem source_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : core2704591 ⊆ P) (h5409181 : 5409181 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hd : 5409181 ∣ p + 1) : p = 238003963 ∨ 1384750335 ≤ p := by
  by_cases heq : p = 238003963
  · exact Or.inl heq
  right
  by_contra! hlt
  have hFull : core5409181 ⊆ P := Finset.insert_subset h5409181 hC
  have hLow := further_prime_ge_of_5409181 hP E hC h5409181
  have hNo10818361 := (excluded_primes_of_5409181 hP E hC h5409181).2.2
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 11)).mp
        (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, F4, _, _, _, F8⟩ := facts hP hK E
  have h5 : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  obtain ⟨k, hk⟩ := twice_dvd (hP p hp).1 (hP p hp).2 (by decide +kernel) hd
  change p + 1 = 10818362 * k at hk
  have hkPos : 0 < k := by omega
  have hkLt : k < 128 := by omega
  have hkLo : 2 ≤ k := by
    by_contra! hsmall
    have heq : p = 10818361 := by omega
    exact hNo10818361 (heq ▸ hp)
  have hkD : k ∣ p + 1 := ⟨10818362, by omega⟩
  have hEnv : k ∣ envelope := by
    refine supported_dvd hkPos (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqCore : q ∈ core5409181 := by
      by_contra hOut
      have := hLow q hqP hOut
      omega
    have hCases := (by decide +kernel : ∀ r ∈ core5409181, r < 128 →
      r ≠ 2 → r ≠ 11 → r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 31 ∨ r = 43 ∨ r = 61 ∨ r = 127) q hqCore (hqSize.trans_lt hkLt) hq2 hq11
    exfalso
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := F3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 5 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 5409181 ∣ 5 + 1) (eq ▸ hd)
    · exact F4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) h5 p hp hqd
    · have eq := F3 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 223 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 5409181 ∣ 223 + 1) (eq ▸ hd)
    · have eq := F3 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 61 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 5409181 ∣ 61 + 1) (eq ▸ hd)
    · have eq := F3 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 30271 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 5409181 ∣ 30271 + 1) (eq ▸ hd)
    · exact F8 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hqd
    · have eq := F3 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 2704591 (hFull (by decide +kernel)) hqd (by decide +kernel)
      exact (by decide +kernel : ¬ 5409181 ∣ 2704591 + 1) (eq ▸ hd)
  have hkNe : k ≠ 22 := by
    intro hk22
    exact heq (by omega)
  have hrow := List.all_eq_true.mp checked k (List.mem_range.mpr hkLt)
  have hEq : 10818362 * k - 1 = p := by omega
  have hfactor : 1 < witness k ∧ witness k < p ∧ witness k ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos (show 2 ≤ k ∧ k ∣ envelope ∧ k ≠ 22 from ⟨hkLo, hEnv, hkNe⟩), hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

end OMA.Erdos1052Z11Source5409181
