import Erdos1052H2Z23After209And300Without223
import Erdos1052H2Z23Source1685503With223138640494591
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private small_extra_prime_cases twice_odd_prime_le_succ from Erdos1052H2Z23After209And300Without223

/-- The core with all three additional simple primes forced after 150220152141823. -/
def coreWithThreeSuppliers : Finset ℕ :=
  insert 223138640494591 coreWith209027057214463And300475393654783

private theorem prime_cases_with_small_factors {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : coreWithThreeSuppliers ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWithThreeSuppliers)
    (hhi : p < 671990251552765)
    (hFactors : ∀ r, r.Prime → r ≠ 2 → r ∈ P → r ∣ p + 1 → r ∈ coreWithThreeSuppliers) :
    p = 335995125776383 ∨ p = 650395101691903 := by
  have hCore : coreWith209027057214463And300475393654783 ⊆ P :=
    (by decide : coreWith209027057214463And300475393654783 ⊆ coreWithThreeSuppliers).trans hC
  have hCore223 : coreWith223138640494591 ⊆ P :=
    (by decide : coreWith223138640494591 ⊆ coreWithThreeSuppliers).trans hC
  have h223 : 223138640494591 ∈ P := hC (by decide)
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hFactors' (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∈ P) (hrd : r ∣ p + 1) :
      r ∈ coreWith209027057214463And300475393654783 := by
    rcases Finset.mem_insert.mp (hFactors r hr hr2 hrP hrd) with heq | h
    · subst r
      obtain ⟨q, ⟨hq, hqd, hLo⟩, _⟩ :=
        unique_supplier_of_223138640494591_with_150220152141823 hP E hm he hCore223
      have heq := F3 223138640494591 (hP _ h223).1 (by decide) (by decide) q hq p hp hqd hrd
      clear * - heq hLo hhi
      omega
    · exact h
  exact (small_extra_prime_cases hP E hm hCore hp (fun h => hout (Finset.mem_insert_of_mem h)) hhi hFactors').resolve_left
    (fun h => hout (h ▸ (by decide : 223138640494591 ∈ coreWithThreeSuppliers)))

/-- Further simple primes are at least 335995125776383 once all three suppliers are present. -/
theorem extra_prime_ge_335995125776383_with_three_suppliers {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : coreWithThreeSuppliers ⊆ P)
    {q : ℕ} (hq : q ∈ P) (hout : q ∉ coreWithThreeSuppliers) :
    335995125776383 ≤ q := by
  classical
  by_contra! hqhi
  let R := P.filter (fun p => p ∉ coreWithThreeSuppliers)
  have hne : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hout⟩⟩
  let p := R.min' hne
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hne)
  have hmin : ∀ r ∈ P, r ∉ coreWithThreeSuppliers → p ≤ r :=
    fun r hr hrout => Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  have hhi := (hmin q hq hout).trans_lt hqhi
  have hFactors (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∈ P)
      (hrd : r ∣ p + 1) : r ∈ coreWithThreeSuppliers := by
    by_contra hrout
    have h := twice_odd_prime_le_succ (hP p hp).1 (hP p hp).2 hr hr2 hrd
    have hle := hmin r hrP hrout
    have h2 := (hP p hp).1.two_le
    clear * - h hle h2
    omega
  rcases prime_cases_with_small_factors hP E hm he hC hp hpout (hhi.trans (by decide)) hFactors with h | h <;> omega

/-- Below twice the new cutoff minus one, further simple primes in the three-supplier core
are either 335995125776383 or 650395101691903. -/
theorem small_extra_prime_cases_with_three_suppliers {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : coreWithThreeSuppliers ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWithThreeSuppliers) (hhi : p < 671990251552765) :
    p = 335995125776383 ∨ p = 650395101691903 := by
  have hFactors (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∈ P)
      (hrd : r ∣ p + 1) : r ∈ coreWithThreeSuppliers := by
    by_contra hrout
    have h := twice_odd_prime_le_succ (hP p hp).1 (hP p hp).2 hr hr2 hrd
    have hle := extra_prime_ge_335995125776383_with_three_suppliers hP E hm he hC hrP hrout
    clear * - h hle hhi
    omega
  exact prime_cases_with_small_factors hP E hm he hC hp hout hhi hFactors

/-- If neither possible small prime occurs, every simple source of 1685503
is at least 671990251552765. -/
theorem supplier_1685503_ge_671990251552765_without_small_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : coreWithThreeSuppliers ⊆ P)
    (h335 : 335995125776383 ∉ P) (h650 : 650395101691903 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hd : 1685503 ∣ p + 1) : 671990251552765 ≤ p := by
  have hout : p ∉ coreWithThreeSuppliers := fun hc =>
    ((by decide : ∀ q ∈ coreWithThreeSuppliers, ¬ 1685503 ∣ q + 1) p hc) hd
  by_contra! hlt
  rcases small_extra_prime_cases_with_three_suppliers hP E hm he hC hp hout hlt with rfl | rfl
  · exact h335 hp
  · exact h650 hp

/-- With one of the two small candidates present, every further simple prime outside the core
and that candidate is at least 671990251552765. -/
theorem extra_prime_ge_671990251552765_with_one_small_case {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : coreWithThreeSuppliers ⊆ P)
    {q : ℕ} (hq : q ∈ P) (hcase : q = 335995125776383 ∨ q = 650395101691903)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWithThreeSuppliers) (hne : p ≠ q) : 671990251552765 ≤ p := by
  by_contra! hlt
  have hpCases := small_extra_prime_cases_with_three_suppliers hP E hm he hC hp hout hlt
  rcases hcase with rfl | rfl
  · rcases hpCases with rfl | rfl
    · exact hne rfl
    · exact small_extra_prime_candidates_incompatible hP E hq hp
  · rcases hpCases with rfl | rfl
    · exact small_extra_prime_candidates_incompatible hP E hp hq
    · exact hne rfl

end OMA.Erdos1052Z23With16927And524287
