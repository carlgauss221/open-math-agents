import Erdos1052Z11SieveAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source1933At77948683

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11SieveAfter10307263 (candidates)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- At the lower cutoff 77948683, the only simple sources of 1933 below
2100000000 are 87093247 and 348372991. -/
theorem source1933_cases_at_77948683_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hFar : ∀ q ∈ P, q ∉ coreWith103 → 77948683 ≤ q)
    (hp : p ∈ P) (hSrc : 1933 ∣ p + 1) :
    p = 87093247 ∨ p = 348372991 ∨ 2100000000 ≤ p := by
  by_cases hHi : p < 2100000000
  · have hNoFixed : ∀ q ∈ coreWith103, ¬ 1933 ∣ q + 1 := by decide
    have hpOut : p ∉ coreWith103 := fun h => hNoFixed p h hSrc
    have hpLo := hFar p hp hpOut
    have h2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 1933).mul_dvd_of_dvd_of_dvd h2 hSrc
    change p + 1 = 3866 * k at hk
    have hkPos : 0 < k := by omega
    have hkSmall : k < 600000 := by omega
    have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
        (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
      by_contra hcOut
      have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
        (by simpa using hc11) p hp hcd
      have hc1933 : c ≠ 1933 := fun h => hcOut (h ▸ (by decide : 1933 ∈ coreWith103))
      have hNotBase : ¬ c ∣ 3866 := by
        intro h
        change c ∣ 2 * 1933 at h
        rcases hc.dvd_mul.mp h with h | h
        · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)
        · exact hc1933 ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 1933)).mp h)
      have hck := (hc.dvd_mul.mp (hk ▸ hcd)).resolve_left hNotBase
      exact (not_le_of_gt ((Nat.le_of_dvd hkPos hck).trans_lt
        (hkSmall.trans (by decide : 600000 < 77948683)))) (hFar c hcP hcOut)
    have hmem := supported_interval_cases hP E hm4 he4 hC hp hpOut hFactors
      ((by decide : 30523381 ≤ 77948683).trans hpLo) hHi
    have hcheck : ∀ q ∈ insert 46137211 candidates,
        77948683 ≤ q → 1933 ∣ q + 1 → q = 87093247 ∨ q = 348372991 := by decide +kernel
    rcases hcheck p hmem hpLo hSrc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Nat.le_of_not_gt hHi))

end OMA.Erdos1052Z11Source1933At77948683
