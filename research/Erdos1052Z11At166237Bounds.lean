import Erdos1052H2Z229

namespace OMA.Erdos1052Z11At166237Bounds

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (fiber_bound two_pow_mul_pow_of_odd_primes_eq B_nonneg)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem twice_dvd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) : 2 * c ∣ p + 1 := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  exact hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hd

private theorem smooth_under_22 {k : ℕ} (hk : 0 < k) (h22 : k < 22)
    (h : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ k → q = 11) :
    k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 11 ∨ k = 16 := by
  obtain ⟨a, b, hab⟩ := two_pow_mul_pow_of_odd_primes_eq hk.ne' h
  have ha : a < 5 := by
    by_contra! ha
    have ht := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    have hb : 1 ≤ 11 ^ b := Nat.one_le_pow _ _ (by decide)
    have hx := Nat.mul_le_mul ht hb
    norm_num at hx
    omega
  have hb : b < 2 := by
    by_contra! hb
    have ht := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hb
    have ha1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    have hx := Nat.mul_le_mul ha1 ht
    norm_num at hx
    omega
  interval_cases a <;> interval_cases b <;> norm_num at hab ⊢ <;> omega

theorem three_assigned_source_bounds {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c = 5323 ∨ c = 16381 ∨ c = 117127) (hd : c ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → c ≤ q) :
    44 * c - 1 ≤ p := by
  have hcop : Nat.Coprime 2 c := by rcases hc with rfl | rfl | rfl <;> decide
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 hcop hd
  have hcl : 22 ≤ c := by rcases hc with rfl | rfl | rfl <;> decide
  by_contra! hl
  have hk22 : k < 22 := by
    by_contra! hn
    have hge := Nat.mul_le_mul_left (2 * c) hn
    have he : (2 * c) * 22 = 44 * c := by ring
    omega
  have hk1 : 0 < k := by
    by_contra! ht
    have : k = 0 := by omega
    simp [this] at hk
  have hsmall := smooth_under_22 hk1 hk22 (fun q hq hq2 hqk => by
    by_contra hn
    have hqpk : q ∣ p + 1 := hk.symm ▸ (hqk.trans (dvd_mul_left k (2 * c)))
    have h₁ := hmin q hq hq2 hn hqpk
    have h₂ := Nat.le_of_dvd hk1 hqk
    omega)
  have hp' : ((2 * c) * k - 1).Prime := by rwa [← hk, Nat.add_sub_cancel]
  rcases hc with rfl | rfl | rfl <;>
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp'

theorem source9811_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 9811 ∣ p + 1) :
    78487 ≤ p := by
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide) hd
  by_contra! hl
  have h : k < 4 := by omega
  have hp' : ((2 * 9811) * k - 1).Prime := by rwa [← hk, Nat.add_sub_cancel]
  interval_cases k <;> norm_num at hp'

theorem source8191_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 8191 ∣ p + 1) :
    p = 16381 ∨ 32763 ≤ p := by
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide) hd
  omega

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def smallMersenne : Finset ℕ := {3, 7, 31, 127, 8191}

private theorem mersenne_exp_ge_17 {p k : ℕ} (hp : p.Prime) (hk : p + 1 = 2 ^ k)
    (hne : p ∉ smallMersenne) : 17 ≤ k := by
  by_contra! hlt
  have hp' : (2 ^ k - 1).Prime := by rwa [← hk, Nat.add_sub_cancel]
  have hn' : 2 ^ k - 1 ∉ smallMersenne := by rwa [← hk, Nat.add_sub_cancel]
  interval_cases k <;> first
    | (norm_num at hp'; done)
    | norm_num [smallMersenne] at hn'

/-- Keep the first five Mersenne primes separate and sum the tail from exponent 17. -/
theorem mersenne_product (β : ℕ → ℚ) {L : Finset ℕ}
    (hLP : ∀ p ∈ L, p.Prime)
    (hform : ∀ p ∈ L, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ ratio p)
    (h3 : 1 ≤ β 3) (h7 : 1 ≤ β 7) (h31 : 1 ≤ β 31)
    (h127 : 1 ≤ β 127) (h8191 : 1 ≤ β 8191) :
    ∏ p ∈ L, β p ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (65536 / 65534) := by
  classical
  let A := L.filter (fun p => p ∈ smallMersenne)
  let R := L.filter (fun p => p ∉ smallMersenne)
  have hA : ∏ p ∈ A, β p ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hs : A ⊆ smallMersenne := fun _ hp => (Finset.mem_filter.mp hp).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hs
      (fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1)
      (fun p hp _ => by
        simp only [smallMersenne, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption)
    unfold smallMersenne at h
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at h
    nlinarith [h]
  have hR : ∏ p ∈ R, β p ≤ (65536 : ℚ) / 65534 := by
    have ht := fiber_bound (u := 65536) (by decide) R (fun p hp => by
      obtain ⟨hL, hx⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, hk⟩ := hform p hL
      have hh := mersenne_exp_ge_17 (hLP p hL) hk hx
      refine ⟨k - 16, by omega, ?_⟩
      rw [show 65536 = 2 ^ 16 by decide, ← pow_add, show k - 16 + 16 = k by omega]
      exact hk)
    have hb := Finset.prod_le_prod (s := R) (f := β) (g := ratio)
      (fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).2)
    exact hb.trans (by norm_num [ratio] at ht ⊢; exact ht)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p ∈ smallMersenne) β]
  exact mul_le_mul hA hR
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1))
    (by positivity)

end OMA.Erdos1052Z11At166237Bounds
