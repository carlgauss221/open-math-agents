import Erdos1052Z11Required524287At228223Second
import Erdos1052Z11SecondWith30271
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThirdAfter30271And228223

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (core)
open OMA.Erdos1052Z11Required524287At228223Second (required_524287_of_228223_second)
open OMA.Erdos1052Z11SecondWith30271
  (extendedCore successor_support_of_smaller_divisors candidate_below_524288)
open private shape_of_supported_successor candidate_of_shape from Erdos1052Z11SecondWith30271

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- If 30271 and 228223 are the first two additional simple primes,
the third is 493567 or 524287. -/
theorem third_additional_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (hC : core ⊆ P) (hNo240283 : 240283 ∉ P)
    (h228223 : 228223 ∈ P) (hMin : ∀ p ∈ P, p ∉ core → 228223 ≤ p) :
    ∃ p ∈ P, p ∉ core ∧ p ≠ 228223 ∧ (p = 493567 ∨ p = 524287) ∧
      ∀ q ∈ P, q ∉ core → q ≠ 228223 → p ≤ q := by
  classical
  have h524287 := required_524287_of_228223_second hP E hm4 he4 h13 hC h228223 hMin
  have hExists : ∃ p, p ∈ P ∧ p ∉ core ∧ p ≠ 228223 :=
    ⟨524287, h524287, by decide, by decide⟩
  let p := Nat.find hExists
  have hp : p ∈ P := (Nat.find_spec hExists).1
  have hpOut : p ∉ core := (Nat.find_spec hExists).2.1
  have hpNe : p ≠ 228223 := (Nat.find_spec hExists).2.2
  have hLeast (q : ℕ) (hq : q ∈ P) (hOut : q ∉ core) (hNe : q ≠ 228223) : p ≤ q :=
    Nat.find_min' hExists ⟨hq, hOut, hNe⟩
  have hUpper := hLeast 524287 h524287 (by decide) (by decide)
  have hLower := hMin p hp hpOut
  have hNoD : ¬ 228223 ∣ p + 1 := by
    intro hd
    have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 228223) hd2 hd
    change p + 1 = 456446 * k at hk
    have hpEq : p = 456445 := by omega
    have hprime := (hP p hp).1
    rw [hpEq] at hprime
    exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 456445) (by decide) (by decide) hprime
  have hC0 : OMA.Erdos1052Z11Without240283.core ⊆ P := fun q hq =>
    hC (Finset.mem_insert_of_mem hq)
  have h30271 : 30271 ∈ P := hC (by decide : 30271 ∈ core)
  obtain ⟨hs, hsq⟩ := successor_support_of_smaller_divisors hP E hm4 he4 hC0 h30271 hp hpOut
    (fun q hq hqLt hqd => by
      change q ∈ core
      by_contra hOut
      have hEq : q = 228223 := by
        by_contra hNe
        exact (not_lt_of_ge (hLeast q hq hOut hNe)) hqLt
      exact hNoD (hEq ▸ hqd))
  have hHi : p < 1500000 := by omega
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ :=
    shape_of_supported_successor (hP 30271 h30271).1 hHi hs hsq
  have hCand := candidate_of_shape (hP p hp).1 (show 93875 ≤ p by omega) hHi
    (fun eq => hNo240283 (eq ▸ hp)) ha hb hc hshape
  have hCases : p = 493567 ∨ p = 524287 := by
    rcases candidate_below_524288 hCand (by omega) with h | h | h | h | h
    · omega
    · omega
    · exact (hpNe h).elim
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨p, hp, hpOut, hpNe, hCases, hLeast⟩

end OMA.Erdos1052Z11ThirdAfter30271And228223
