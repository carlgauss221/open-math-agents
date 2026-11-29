import Erdos1052H2Z53ExcludeNinth1073733343
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open private initialCore from Erdos1052H2Z53After46019263

/-- In the complete 6781 chain through 304899883, the least further simple
    prime is one of the six remaining candidates. -/
theorem large_h2_ninth_additional_simple_prime_cases_without_1073733343 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n)
    (hd16777183 : 16777183 ∣ n) (hd46019263 : 46019263 ∣ n) (hd92045311 : 92045311 ∣ n)
    (hd111099103 : 111099103 ∣ n) (hd152450047 : 152450047 ∣ n)
    (hd252495391 : 252495391 ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 53 → r ∉ initialCore → 46019263 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ coreAfter304899883 ∧
      p ∈ ({1210948663,2147483647,5779718143,11781799807,14220685183,14227051183} : Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 → q ∉ coreAfter304899883 → p ≤ q := by
  have hn107 := large_h2_not_dvd_1073733343_after_304899883 h hS he h4 ha hd3391 hd6781
    hn107773 hn1048573 hd16777183 hd46019263 hd92045311 hd111099103 hd152450047 hd252495391 hmin
  obtain ⟨p, hp, hpd, hpSimple, hpOut, hpCases, hpMin⟩ := large_h2_ninth_additional_simple_prime_cases_after_304899883
    h hS he h4 ha hd3391 hd6781 hn107773 hn1048573 hd16777183 hd46019263 hd92045311
    hd111099103 hd152450047 hd252495391 hmin
  have hpNe : p ≠ 1073733343 := fun hEq => hn107 (hEq ▸ hpd)
  have hCheck : ∀ p ∈ ninthCandidates, p ≠ 1073733343 →
      p ∈ ({1210948663,2147483647,5779718143,11781799807,14220685183,14227051183} : Finset ℕ) :=
    by decide +kernel
  exact ⟨p, hp, hpd, hpSimple, hpOut, hCheck p hpCases hpNe, hpMin⟩

end OMA.Erdos1052Z53With421.Branch6781
