import Erdos1052H2Z23After198531583Cutoff
import Erdos1052H2Z23Source16777183

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

/-- The compulsory simple primes when 797372287 extends the core containing 198531583. -/
def coreWith797372287 : Finset ℕ := insert 797372287 core198

/-- With 797372287 present, the unique simple supplier of 16777183 has only three close options. -/
theorem supplier_16777183_cases_with_797372287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : coreWith797372287 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 16777183 ∣ p + 1) :
    p ∈ ({104507354603887, 209027057214463, 1727739269788303} : Finset ℕ) ∨
      4652556014390401 ≤ p := by
  have hbase : extendedCore ⊆ P := (by decide : extendedCore ⊆ coreWith797372287).trans hC
  have h168 : 1685503 ∈ P := hC (by decide)
  have h622 : 6229471 ∈ P := hC (by decide)
  have h16 : 16777183 ∈ P := hC (by decide)
  have h138 : 138657247 ∈ P := hC (by decide)
  have h198 : 198531583 ∈ P := hC (by decide)
  have h797 : 797372287 ∈ P := hC (by decide)
  have hout : p ∉ coreWith797372287 := fun hc =>
    ((by decide : ∀ r ∈ coreWith797372287, ¬ 16777183 ∣ r + 1) p hc) hd
  have hCore198 : core198 ⊆ P := (by decide : core198 ⊆ coreWith797372287).trans hC
  have hlo := extra_prime_ge_221348370248_of_797372287 hP E hCore198 h797 hp hout
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hrdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h733 : ¬ 733 ∣ p + 1 := fun h =>
    hout ((supplier_733_eq_198531583 hP E h198 hp h) ▸ (by decide : 198531583 ∈ coreWith797372287))
  have h8191 : ¬ 8191 ∣ p + 1 := fun h =>
    hout ((F3 8191 (hP _ (hC (by decide : 8191 ∈ coreWith797372287))).1 (by decide) (by decide)
      p hp 138657247 h138 h (by decide)) ▸ (by decide : 138657247 ∈ coreWith797372287))
  obtain ⟨q, ⟨hq, hqd, hcases⟩, _⟩ := unique_supplier_of_16777183 hP E hm he hbase h168 h622 h16
  have heq := F3 16777183 (hP _ h16).1 (by decide) (by decide) q hq p hp hqd hd
  rw [heq] at hcases
  rcases hcases with h | h
  · left
    exact (show ∀ r ∈ ({17750259613, 24595350277, 100742554738687, 104507354603887,
          209027057214463, 809140182251263, 1727739269788303} : Finset ℕ),
          221348370248 ≤ r → ¬ 733 ∣ r + 1 → ¬ 8191 ∣ r + 1 →
          r ∈ ({104507354603887, 209027057214463, 1727739269788303} : Finset ℕ) from by decide)
      p h hlo h733 h8191
  · exact Or.inr h

/-- The balanced branch with 797372287 raises every simple supplier of 16777183 to 104507354603887. -/
theorem supplier_16777183_ge_104507354603887_with_797372287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : coreWith797372287 ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hd : 16777183 ∣ p + 1) :
    104507354603887 ≤ p := by
  rcases supplier_16777183_cases_with_797372287 hP E hm he hC hp hd with h | h
  · exact (show ∀ r ∈ ({104507354603887, 209027057214463, 1727739269788303} : Finset ℕ),
        104507354603887 ≤ r from by decide) p h
  · exact (by decide : 104507354603887 ≤ 4652556014390401).trans h

end OMA.Erdos1052Z23With16927And524287
