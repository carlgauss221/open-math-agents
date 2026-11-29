import Erdos1052Z11SecondWith524287
import Erdos1052Z11SourcesWith9811
import Erdos1052Z11Sources5503After223
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceBoundsAfter1048447

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core)
open OMA.Erdos1052Z11SourcesWith9811 (assigned_source9811_ge)
open OMA.Erdos1052Z11Sources5503After223 (source5503_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open OMA.Erdos1052Z11SecondWith524287 (candidates)
open private shape_of_supported_successor candidate_of_shape from Erdos1052Z11SecondWith524287

private theorem second_successor_support {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core)
    (hmin : ∀ q ∈ P, q ∉ core → q ≠ 524287 → 1048447 ≤ q)
    (hbound : p < 1500000) (hne1048573 : p ≠ 1048573) (hne1397761 : p ≠ 1397761) :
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
    by_cases hq524 : q = 524287
    · subst q
      obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 524287)
        (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hqd
      change p + 1 = 1048574 * k at hk
      exact (hne1048573 (by omega)).elim
    have hqP := F1 q hqp hq2 (by simpa using hq11) p hp hqd
    have hqle := two_mul_le hqp hq2 (hP p hp).1 (hP p hp).2 hqd
    have hqsmall := hqp.two_le
    have hqC : q ∈ core := by
      by_contra hno
      have := hmin q hqP hno hq524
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
          (hC (by decide : 5503 ∈ core)) E hp hqd with rfl | h | h
      · exact (hne1397761 rfl).elim
      · omega
      · omega
    · decide
    · decide
  have no9811 : ¬ 9811 ∣ p + 1 := by
    intro hd
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 9811)
      (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
    have hkpos : 0 < k := by omega
    have hklt : k < 77 := by omega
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

/-- If the second additional prime is at least 1048447, every extra simple
prime in [1048447,1500000) belongs to the finite list. -/
theorem additional_cases {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core) (hlo : 1048447 ≤ p)
    (hmin : ∀ q ∈ P, q ∉ core → q ≠ 524287 → 1048447 ≤ q) (hbound : p < 1500000) :
    p ∈ candidates := by
  by_cases h1048573 : p = 1048573
  · subst p; decide
  by_cases h1397761 : p = 1397761
  · subst p; decide
  obtain ⟨hsupport, hsq⟩ :=
    second_successor_support hP E hm he hC hsource1933 hp hout hmin hbound h1048573 h1397761
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hbound hsupport hsq
  exact candidate_of_shape (hP p hp).1 (hP p hp).2 (by omega) hbound ha hb hc hshape

/-- The minimum possible simple sources of 127 and 241 when the second
additional prime is at least 1048447. -/
theorem source_bounds {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hcut : ∀ q ∈ P, q ∉ core → q ≠ 524287 → 1048447 ≤ q)
    (hp : p ∈ P) :
    (127 ∣ p + 1 → 1397761 ≤ p) ∧ (241 ∣ p + 1 → 1283083 ≤ p) := by
  have candidate {r : ℕ} (hr : r = 127 ∨ r = 241)
      (hd : r ∣ p + 1) (hhi : p < 1500000) : p ∈ candidates ∧ 1048447 ≤ p := by
    have hout : p ∉ core := by
      intro hc
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hr with rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
    have hne : p ≠ 524287 := by
      rintro rfl
      rcases hr with rfl | rfl <;> norm_num at hd
    have hlo := hcut p hp hout hne
    exact ⟨additional_cases hP E hm he hC hsource1933 hp hout hlo hcut hhi, hlo⟩
  constructor
  · intro hd
    by_contra! hsmall
    obtain ⟨hc, hlo⟩ := candidate (Or.inl rfl) hd (hsmall.trans (by decide))
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega
  · intro hd
    by_contra! hsmall
    obtain ⟨hc, hlo⟩ := candidate (Or.inr rfl) hd (hsmall.trans (by decide))
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega

end OMA.Erdos1052Z11SourceBoundsAfter1048447
