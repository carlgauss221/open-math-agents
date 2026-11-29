import Erdos1052Z11LeastExtraWith9811
import Erdos1052Z11SourcesWith9811
import Erdos1052Z11Sources5503After223
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SecondWith493567

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core additional_ge_92300_of_balance)
open OMA.Erdos1052Z11SourcesWith9811 (assigned_source9811_ge)
open OMA.Erdos1052Z11Sources5503After223 (source5503_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private shape_of_supported_successor candidate_of_shape from Erdos1052Z11LeastExtraWith9811
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The successor of a simple prime below twice the minimum outside the core
has no prime factors outside the six displayed primes. Its factors other
than 2 and 11 occur to exponent at most one. -/
private theorem successor_support {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core)
    (hmin : ∀ q ∈ P, q ∉ core → 493567 ≤ q) (hbound : p < 987133) :
    (p + 1).primeFactors ⊆ ({2, 11, 127, 241, 5323, 8191} : Finset ℕ) ∧
      (∀ q ∈ ({127, 241, 5323, 8191} : Finset ℕ), ¬ q * q ∣ p + 1) := by
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have avoids {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hr : r ∈ core) (hdr : q ∣ r + 1) : ¬ q ∣ p + 1 :=
    fun hqd => hout (F3 q hq hq2 (by simpa using hq11) p hp r (hC hr) hqd hdr ▸ hr)
  have allowed (q : ℕ) (hqp : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hqd : q ∣ p + 1) :
      q = 127 ∨ q = 241 ∨ q = 5323 ∨ q = 9811 ∨ q = 8191 := by
    have hqP := F1 q hqp hq2 (by simpa using hq11) p hp hqd
    have hqle := two_mul_le hqp hq2 (hP p hp).1 (hP p hp).2 hqd
    have hqsmall := hqp.two_le
    have hqC : q ∈ core := by
      by_contra hno
      have := hmin q hqP hno
      omega
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact (hout (h3 p hp hqd ▸ (by decide : 5 ∈ core))).elim
    · exact (h5 p hp hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 223 ∈ core) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 61 ∈ core) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 5503 ∈ core) (by decide) hqd).elim
    · exact (F8 61 hqp hq2 (by decide) h61d p hp hqd).elim
    · decide
    · exact (avoids hqp hq2 hq11 (by decide : 9811 ∈ core) (by decide) hqd).elim
    · decide
    · exact (avoids hqp hq2 hq11 (by decide : 1933 ∈ core) (by decide) hqd).elim
    · have hlarge := hsource1933 p hp hqd
      omega
    · decide
    · rcases source5503_cases_of_balance hP hm he (hC (by decide : 223 ∈ core))
          (hC (by decide : 5503 ∈ core)) E hp hqd with h | h | h <;> omega
    · decide
    · decide
  have no9811 : ¬ 9811 ∣ p + 1 := by
    intro hd
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 9811)
      (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
    have hkpos : 0 < k := by omega
    have hklt : k < 51 := by omega
    have smallest (q : ℕ) (hqp : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
        (hqd : q ∣ p + 1) : 9811 ≤ q := by
      by_cases hq : q = 9811
      · exact hq.ge
      have hqm := hqd
      rw [hk] at hqm
      have hqk : q ∣ k := (hqp.dvd_mul.mp hqm).resolve_left (fun hqmul =>
        (hqp.dvd_mul.mp hqmul).elim
          (fun hqdiv => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hqdiv))
          (fun hqdiv => hq ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hqdiv)))
      have hqle := Nat.le_of_dvd hkpos hqk
      rcases allowed q hqp hq2 hq11 hqd with h | h | h | h | h <;> omega
    have hbig := assigned_source9811_ge hP E hC hp hd smallest
    omega
  constructor
  · intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q; decide
    by_cases hq11 : q = 11
    · subst q; decide
    rcases allowed q hqp hq2 hq11 hqd with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact (no9811 hqd).elim
    · decide
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact F6 _ (by norm_num) (by decide) (by decide) p hp

/-- With 493567 the least prime outside the 9811 core, the only
possible additional simple primes below 987133 are 524287 and 676147. -/
theorem additional_below_987133 {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (h493567 : 493567 ∈ P)
    (hp : p ∈ P) (hout : p ∉ core) (hne : p ≠ 493567)
    (hmin : ∀ q ∈ P, q ∉ core → 493567 ≤ q) (hbound : p < 987133) :
    p = 524287 ∨ p = 676147 := by
  obtain ⟨hsupport, hsq⟩ := successor_support hP E hm he hC hsource1933 hp hout hmin hbound
  have hlarge := hmin p hp hout
  have hsmall : p < 1000000 := by omega
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hsmall hsupport hsq
  have hcases := candidate_of_shape (hP p hp).1 (hP p hp).2
    (additional_ge_92300_of_balance hP E hC hp hout) hsmall ha hb hc hshape
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  have F3 := (facts hP hK E).2.2.1
  have no241 (hd : 241 ∣ p + 1) : False :=
    hne (F3 241 (by decide) (by decide) (by decide) p hp 493567 h493567 hd (by decide))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · exact (hne rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (no241 (by decide)).elim
  · exact (no241 (by decide)).elim

end OMA.Erdos1052Z11SecondWith493567
