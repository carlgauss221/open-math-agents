import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-!
# The z = 23 case with 3 dividing the 2-exponent

The factor 2^m + 1 consumes 13, so the simple prime 13 is the only
source of 7. The resulting weights and the two first 23-fibres give
an upper bound strictly below 2 when m ≥ 22 and e ≥ 32.
-/

namespace OMA.Erdos1052Z23Three

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen mersenne_bound two_pow_of_no_odd_prime
    two_pow_mul_pow_of_odd_primes_eq one_add_le_B fiber_bound zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx127 far_step kk_le table_close)

private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then A 5 else if p = 7 then 16 / 13 else
  if p = 13 then A 13 else if p = 31 then 1 else if p = 127 then A 127 * B 4063 else
  if p = 367 then A 367 * (A 733 * B 7329) else if p = 733 then A 733 * B 7329 else
  if p = 1471 then A 1471 * B 5883 else B p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (hn31 : p ≠ 31) :
    A p ≤ weight p ∧ weight p ≤ B p := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight, A, B]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight, A, B]
  rcases eq_or_ne p 7 with rfl | h7
  · norm_num [weight, A, B]
  rcases eq_or_ne p 13 with rfl | h13
  · norm_num [weight, A, B]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [weight, A, B]
  rcases eq_or_ne p 367 with rfl | h367
  · norm_num [weight, A, B]
  rcases eq_or_ne p 733 with rfl | h733
  · norm_num [weight, A, B]
  rcases eq_or_ne p 1471 with rfl | h1471
  · norm_num [weight, A, B]
  have hw : weight p = B p := by simp [weight, h3, h5, h7, h13, hn31, h127, h367, h733, h1471]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem shifted_fiber {u s : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, ∃ k, s < k ∧ p + 1 = 2 ^ k * u)
    (hβ : ∀ p ∈ Q, 0 ≤ weight p ∧ weight p ≤ B p) :
    ∏ p ∈ Q, weight p ≤ ((2 ^ s * u : ℕ) : ℚ) / (((2 ^ s * u : ℕ) : ℚ) - 2) := by
  refine (Finset.prod_le_prod (fun p hp => (hβ p hp).1) (fun p hp => (hβ p hp).2)).trans ?_
  apply fiber_bound (u := 2 ^ s * u) (hu.trans (Nat.le_mul_of_pos_left u (pow_pos (by norm_num) s)))
  intro p hp
  obtain ⟨k, hk, hpk⟩ := hQ p hp
  refine ⟨k - s, by omega, ?_⟩
  rw [hpk, ← mul_assoc, ← pow_add]
  congr 2
  omega

private theorem first_fibre_small {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 11)
    (hp : (2 ^ k * 23 - 1).Prime) : 2 ^ k * 23 - 1 = 367 ∨ 2 ^ k * 23 - 1 = 1471 := by
  interval_cases k <;> first | (norm_num at hp; done) | norm_num

private theorem second_fibre_start {k : ℕ} (hk : 1 ≤ k)
    (hp : (2 ^ k * 23 ^ 2 - 1).Prime) : 2 < k := by
  by_contra! hs
  interval_cases k <;> norm_num at hp

private theorem first_fibre {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * 23)
    (hβ : ∀ p ∈ Q, 0 ≤ weight p ∧ weight p ≤ B p) :
    ∏ p ∈ Q, weight p ≤ weight 367 * weight 1471 * (47104 / 47102 : ℚ) := by
  let T : Finset ℕ := {367, 1471}
  let S := Q.filter (fun p => p ∈ T)
  let U := Q.filter (fun p => p ∉ T)
  have hs : ∏ p ∈ S, weight p ≤ weight 367 * weight 1471 := by
    have hsub : S ⊆ T := fun p hp => (Finset.mem_filter.mp hp).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := weight) hsub
      (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1) (fun p hp _ => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num [weight, A, B])
    simpa only [T, Finset.prod_pair (by decide : (367 : ℕ) ≠ 1471)] using hle
  have htRaw : ∏ p ∈ U, weight p ≤ ((2 ^ 11 * 23 : ℕ) : ℚ) / (((2 ^ 11 * 23 : ℕ) : ℚ) - 2) := by
    apply shifted_fiber (u := 23) (s := 11) (by norm_num)
    · intro p hp
      obtain ⟨hmem, hout⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprime, k, hk, hpk⟩ := hQ p hmem
      refine ⟨k, ?_, hpk⟩
      by_contra! hsmall
      have hcalc : p = 2 ^ k * 23 - 1 := by omega
      apply hout
      simpa only [T, Finset.mem_insert, Finset.mem_singleton, hcalc] using
        first_fibre_small hk hsmall (hcalc ▸ hprime)
    · exact fun p hp => hβ p (Finset.mem_filter.mp hp).1
  have ht : ∏ p ∈ U, weight p ≤ (47104 / 47102 : ℚ) := by norm_num at htRaw ⊢; exact htRaw
  change ∏ p ∈ Q, weight p ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun p => p ∈ T) weight]
  exact mul_le_mul hs ht (Finset.prod_nonneg fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1)
    (by norm_num [weight, A, B])

private def leafCap : ℚ :=
  (weight 367 * weight 1471 * (47104 / 47102)) * ((2116 / 2114) * (12167 / 12164))

set_option maxHeartbeats 1500000 in
private theorem leaves_bound {L : Finset ℕ}
    (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 23)
    (hβ : ∀ p ∈ L, 0 ≤ weight p ∧ weight p ≤ B p) :
    ∏ p ∈ L.filter (fun p => 23 ∣ p + 1), weight p ≤ leafCap := by
  classical
  let W := L.filter (fun p => 23 ∣ p + 1)
  have hW : ∀ p ∈ W, ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ p + 1 = 2 ^ k * 23 ^ j := by
    intro p hp
    obtain ⟨hmem, hz⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 23)
      (by omega) (hform p hmem)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra! hk
      have hk0 : k = 0 := by omega
      subst k
      have ho := (hL p hmem).1.eq_two_or_odd.resolve_left (hL p hmem).2
      have hp23 : (23 ^ j : ℕ) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 23))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hp23
      omega
    · by_contra! hj
      have hj0 : j = 0 := by omega
      subst j
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hz
      exact (by decide : (23 : ℕ) ≠ 2)
        ((Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
          ((by norm_num : Nat.Prime 23).dvd_of_dvd_pow hz))
  choose! k j hkj using hW
  let Q₁ := W.filter (fun p => j p = 1)
  let R := W.filter (fun p => ¬ j p = 1)
  let Q₂ := R.filter (fun p => j p = 2)
  let Q₃ := R.filter (fun p => ¬ j p = 2)
  have h₁ : ∏ p ∈ Q₁, weight p ≤ weight 367 * weight 1471 * (47104 / 47102 : ℚ) := by
    apply first_fibre
    · intro p hp
      obtain ⟨hpW, hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hk, _, he⟩ := hkj p hpW
      refine ⟨(hL p (Finset.mem_filter.mp hpW).1).1, k p, hk, ?_⟩
      simpa only [hj, pow_one] using he
    · exact fun p hp => hβ p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have h₂Raw : ∏ p ∈ Q₂, weight p ≤ ((2 ^ 2 * 23 ^ 2 : ℕ) : ℚ) / (((2 ^ 2 * 23 ^ 2 : ℕ) : ℚ) - 2) := by
    apply shifted_fiber (u := 23 ^ 2) (s := 2) (by norm_num)
    · intro p hp
      obtain ⟨hpR, hj⟩ := Finset.mem_filter.mp hp
      have hpW := (Finset.mem_filter.mp hpR).1
      obtain ⟨hk, _, he⟩ := hkj p hpW
      rw [hj] at he
      have hcalc : p = 2 ^ k p * 23 ^ 2 - 1 := by omega
      exact ⟨k p, second_fibre_start hk (hcalc ▸ (hL p (Finset.mem_filter.mp hpW).1).1), he⟩
    · exact fun p hp => hβ p
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have h₂ : ∏ p ∈ Q₂, weight p ≤ (2116 / 2114 : ℚ) := by norm_num at h₂Raw ⊢; exact h₂Raw
  have h₃Raw : ∏ p ∈ Q₃, weight p ≤ (23 : ℚ) ^ 3 / ((23 : ℚ) ^ 3 - 3) := by
    refine (Finset.prod_le_prod (fun p hp => (hβ p
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1)
      (fun p hp => (hβ p
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).2)).trans ?_
    apply zleaf_bound (z := 23) (by norm_num) 3 (by norm_num)
    intro p hp
    obtain ⟨hpR, hj₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpW, hj₁⟩ := Finset.mem_filter.mp hpR
    obtain ⟨hk, hj, he⟩ := hkj p hpW
    exact ⟨k p, j p, hk, by omega, he⟩
  have h₃ : ∏ p ∈ Q₃, weight p ≤ (12167 / 12164 : ℚ) := by norm_num at h₃Raw ⊢; exact h₃Raw
  have hnonneg : ∀ p ∈ W, 0 ≤ weight p := fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1
  have hsplit1 : ∏ p ∈ W, weight p = (∏ p ∈ Q₁, weight p) * ∏ p ∈ R, weight p :=
    (Finset.prod_filter_mul_prod_filter_not W (fun p => j p = 1) weight).symm
  have hsplit2 : ∏ p ∈ R, weight p = (∏ p ∈ Q₂, weight p) * ∏ p ∈ Q₃, weight p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => j p = 2) weight).symm
  rw [hsplit1, hsplit2]
  exact mul_le_mul h₁ (mul_le_mul h₂ h₃
      (Finset.prod_nonneg fun p hp => hnonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (by norm_num))
    (mul_nonneg
      (Finset.prod_nonneg fun p hp => hnonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (Finset.prod_nonneg fun p hp => hnonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1))
    (by norm_num [weight, A, B])

private theorem even_multiplier {c p k : ℕ} (hc : c % 2 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (heq : p + 1 = c * k) : 2 ∣ k := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have htwo : 2 ∣ p + 1 := by omega
  exact (Nat.prime_two.dvd_mul.mp (heq ▸ htwo)).resolve_left (by omega)

private theorem parent367 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 367 ∣ p + 1) :
    p = 733 ∨ 1467 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  have he := even_multiplier (by decide : 367 % 2 = 1) hp hp2 hk
  omega

private theorem parent733 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 733 ∣ p + 1)
    (hno3 : ¬ 3 ∣ p + 1) : 7329 ≤ p := by
  by_contra! ht
  obtain ⟨k, hk⟩ := hd
  have he := even_multiplier (by decide : 733 % 2 = 1) hp hp2 hk
  have hkCases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by clear * - ht hk he; omega
  rcases hkCases with rfl | rfl | rfl | rfl
  · have heq : p = 1465 := by omega
    subst p
    norm_num at hp
  · have heq : p = 2931 := by omega
    subst p
    norm_num at hp
  · have heq : p = 4397 := by omega
    subst p
    exact hno3 (by decide)
  · have heq : p = 5863 := by omega
    subst p
    norm_num at hp

private theorem parent1471 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 1471 ∣ p + 1) :
    5883 ≤ p := by
  by_contra! ht
  obtain ⟨k, hk⟩ := hd
  have he := even_multiplier (by decide : 1471 % 2 = 1) hp hp2 hk
  have hk2 : k = 2 := by clear * - ht hk he; omega
  have heq : p = 2941 := by omega
  subst p
  norm_num at hp

private theorem thirteen_root {m : ℕ} (hm : m % 12 = 6) : 13 ∣ 2 ^ m + 1 := by
  have hm' : m = 12 * (m / 12) + 6 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, hm', pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxHeartbeats 1500000 in
private theorem large_balance_impossible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm3 : 3 ∣ m) (hm : 22 ≤ m) (he : 32 ≤ e) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨h3P, h5P, hno5, hsrc3⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, F2, F3, F4, _, _, _, _⟩ := facts hP hK E
  have hroot := thirteen_root (m := m) (by omega)
  have h13P := F2 13 (by decide) (by decide) (by decide) hroot
  have h7P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hno31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hβ : ∀ p ∈ P, A p ≤ weight p ∧ weight p ≤ B p :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun hp31 => hno31 (hp31 ▸ hp))
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({23} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      weight c ≠ B c → A c * weight p ≤ weight c := by
    intro p hp c hc hd hl hneq
    rcases eq_or_ne c 3 with rfl | hc3
    · rw [hsrc3 p hp hd]
      norm_num [weight, A, B]
    rcases eq_or_ne c 5 with rfl | hc5
    · exact (hno5 p hp hd).elim
    rcases eq_or_ne c 7 with rfl | hc7
    · rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weight, A, B]
    rcases eq_or_ne c 13 with rfl | hc13
    · exact (F4 13 (by decide) (by decide) (by decide) hroot p hp hd).elim
    rcases eq_or_ne c 31 with rfl | hc31
    · exact (hno31 hc).elim
    rcases eq_or_ne c 127 with rfl | hc127
    · exact far_step (c := 127) (N := 4063) (by norm_num)
        (nx127 (by decide) (hP p hp).1 hd hl) (hβ p hp).2 (by norm_num [weight, A, B])
    rcases eq_or_ne c 367 with rfl | hc367
    · rcases parent367 (hP p hp).1 (hP p hp).2 hd with rfl | hfar
      · norm_num [weight, A, B]
      · exact far_step (c := 367) (N := 1467) (by norm_num) hfar (hβ p hp).2
          (by norm_num [weight, A, B])
    rcases eq_or_ne c 733 with rfl | hc733
    · have hno3p : ¬ 3 ∣ p + 1 := fun h => by
        rw [hsrc3 p hp h] at hd
        norm_num at hd
      exact far_step (c := 733) (N := 7329) (by norm_num)
        (parent733 (hP p hp).1 (hP p hp).2 hd hno3p) (hβ p hp).2 (by norm_num [weight, A, B])
    rcases eq_or_ne c 1471 with rfl | hc1471
    · exact far_step (c := 1471) (N := 5883) (by norm_num)
        (parent1471 (hP p hp).1 (hP p hp).2 hd) (hβ p hp).2 (by norm_num [weight, A, B])
    exact (hneq (by simp [weight, hc3, hc5, hc7, hc13, hc31, hc127, hc367, hc733, hc1471])).elim
  obtain ⟨L, hLP, hLf, hmain⟩ := master_gen hP hK (pow_pos hz.pos _) E weight hβ hStep
  have hLf' : ∀ p ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 23 :=
    fun p hp c hcp hc2 hd => Finset.mem_singleton.mp (hLf p hp c hcp hc2 hd)
  have hBpos : ∀ p ∈ L, 0 < weight p := by
    intro p hp
    refine lt_of_lt_of_le ?_ (hβ p (hLP hp)).1
    unfold A
    positivity
  let M := L.filter (fun p => ¬ 23 ∣ p + 1)
  let W := L.filter (fun p => 23 ∣ p + 1)
  let C : ℚ := (weight 3 * weight 7 * weight 31 * weight 127) * (2048 / 2047)
  have hM : ∏ p ∈ M, weight p ≤ C := by
    apply mersenne_bound weight
    · exact fun p hp => (hP p (hLP (Finset.mem_filter.mp hp).1)).1
    · intro p hp
      obtain ⟨hpL, hnz⟩ := Finset.mem_filter.mp hp
      exact two_pow_of_no_odd_prime (fun c hcp hc2 hd => hnz (hLf' p hpL c hcp hc2 hd ▸ hd))
    · exact fun p hp => ⟨hBpos p (Finset.mem_filter.mp hp).1,
        (hβ p (hLP (Finset.mem_filter.mp hp).1)).2⟩
    · norm_num [weight, A, B]
  have hW : ∏ p ∈ W, weight p ≤ leafCap := leaves_bound (fun p hp => hP p (hLP hp)) hLf'
    (fun p hp => ⟨(hBpos p hp).le, (hβ p (hLP hp)).2⟩)
  have hProd : ∏ p ∈ L, weight p ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => 23 ∣ p + 1) weight, mul_comm (∏ p ∈ W, weight p)]
    exact mul_le_mul hM hW (Finset.prod_nonneg fun p hp => (hBpos p (Finset.mem_filter.mp hp).1).le)
      (by norm_num [C, weight, A, B])
  have hUpper : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      (((1 + 23 ^ e : ℕ) : ℚ) / ((23 ^ e : ℕ) : ℚ)) * (C * leafCap) :=
    hmain.trans (mul_le_mul_of_nonneg_left hProd (by positivity))
  exact table_close hm hUpper (by positivity) (kk_le (a := 23) (by decide) (le_refl _) he)
    (by norm_num [C, weight, A, B]) (by norm_num [leafCap, weight, A, B]) (le_refl _)
    (by norm_num [C, leafCap, weight, A, B])

/-- The 2-exponent is at most 21 when z = 23 and it is divisible by 3. -/
theorem two_exponent_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (h3 : 3 ∣ padicValNat 2 n) : padicValNat 2 n ≤ 21 := by
  by_contra! hm
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 23 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero he)
  exact large_balance_impossible hP E h4 h3 (by omega) he32

end OMA.Erdos1052Z23Three

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  refine ⟨21, ?_⟩
  intro n h hS he _ _ h4 _ _ _ hthree _ _
  exact OMA.Erdos1052Z23Three.two_exponent_bound h hS he h4 hthree
