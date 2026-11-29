import Erdos1052H2Z53Complete524287Sources
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open private short_cofactor_shape from Erdos1052H2Z53Complete524287Sources

/-- Possible small simple sources for each divisor in the 16381 source chain
and the independent divisor 46019263. -/
def furtherSourceCandidates (q : ℕ) : Finset ℕ :=
  if q = 3472771 then {6945541, 111128671} else
  if q = 6945541 then {13891081} else
  if q = 13891081 then {1778058367, 2944909171} else
  ∅

private theorem source_table_3472771 {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 254)
    (hp : (3472771 * (2 ^ i * 53 ^ j) - 1).Prime) :
    3472771 * (2 ^ i * 53 ^ j) - 1 ∈ furtherSourceCandidates 3472771 := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 137) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5231) (by decide) (by decide) (by decide) hp).elim

private theorem source_table_6945541 {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 254)
    (hp : (6945541 * (2 ^ i * 53 ^ j) - 1).Prime) :
    6945541 * (2 ^ i * 53 ^ j) - 1 ∈ furtherSourceCandidates 6945541 := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 311) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11423) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp).elim

private theorem source_table_13891081 {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 254)
    (hp : (13891081 * (2 ^ i * 53 ^ j) - 1).Prime) :
    13891081 * (2 ^ i * 53 ^ j) - 1 ∈ furtherSourceCandidates 13891081 := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 4723) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide

private theorem source_table_46019263 {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 254)
    (hp : (46019263 * (2 ^ i * 53 ^ j) - 1).Prime) :
    46019263 * (2 ^ i * 53 ^ j) - 1 ∈ furtherSourceCandidates 46019263 := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 2459) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 277) (by decide) (by decide) (by decide) hp).elim

/-- For these divisors, any simple source with cofactor below 254 is one of the certified candidates. -/
theorem further_simple_source_cases_complete_8191 {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (hq : q ∈ P) (hp : p ∈ P)
    (hqCases : q = 3472771 ∨ q = 6945541 ∨ q = 13891081 ∨ q = 46019263)
    (hd : q ∣ p + 1) :
    p ∈ furtherSourceCandidates q ∨ q * 254 - 1 ≤ p := by
  by_cases hfar : q * 254 - 1 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 254 := by
    by_contra! hlarge
    have hlo := Nat.mul_le_mul_left q hlarge
    omega
  have hbig : 422 < q := by rcases hqCases with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨i, j, hi0, hi, hj, hform⟩ := short_cofactor_shape hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 hq hp hbig hk hlim
  have hEq : p = q * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hprime := hEq ▸ (hP p hp).1
  rw [hEq]
  rcases hqCases with rfl | rfl | rfl | rfl
  · exact source_table_3472771 hi0 hi hj (hform ▸ hlim) hprime
  · exact source_table_6945541 hi0 hi hj (hform ▸ hlim) hprime
  · exact source_table_13891081 hi0 hi hj (hform ▸ hlim) hprime
  · exact source_table_46019263 hi0 hi hj (hform ▸ hlim) hprime

end OMA.Erdos1052Z53With421.Branch8191
