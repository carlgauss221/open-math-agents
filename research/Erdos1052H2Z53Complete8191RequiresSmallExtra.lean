import Erdos1052H2Z53Complete8191SourceClosure
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B
    zleaf_bound B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)

open private ratio leafExceptions shifted_fiber_bound split_product from Erdos1052H2Z53Without6781

private theorem small_chain_leaf_1 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 33)
    (hp : (2 ^ k * 53 ^ 1 - 1).Prime) : 2 ^ k * 53 ^ 1 - 1 ∈ refinedLeafExceptions := by
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 163) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 47) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11953) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 37) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

private theorem small_chain_leaf_2 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 23)
    (hp : (2 ^ k * 53 ^ 2 - 1).Prime) : 2 ^ k * 53 ^ 2 - 1 ∈ refinedLeafExceptions := by
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 41) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 167) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 2999) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 577) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 41) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim

private theorem small_chain_leaf_3 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 22)
    (hp : (2 ^ k * 53 ^ 3 - 1).Prime) : 2 ^ k * 53 ^ 3 - 1 ∈ refinedLeafExceptions := by
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3061) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 14197) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 43) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 293) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim

private theorem small_chain_leaf_4 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 15)
    (hp : (2 ^ k * 53 ^ 4 - 1).Prime) : 2 ^ k * 53 ^ 4 - 1 ∈ refinedLeafExceptions := by
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 4481) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7841) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5743) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3767) (by decide) (by decide) (by decide) hp).elim

private theorem small_chain_leaf_5 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 11)
    (hp : (2 ^ k * 53 ^ 5 - 1).Prime) : 2 ^ k * 53 ^ 5 - 1 ∈ refinedLeafExceptions := by
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 70621) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 59) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
private def chainLeafTail : ℚ :=
  (455266533376 / 455266533374) * ((23563599872 / 23563599870) * ((624435396608 / 624435396606) * ((258555281408 / 258555281406) * ((856464369664 / 856464369662) * ((53 ^ 6 / (53 ^ 6 - 3)))))))

private theorem chain_leaf_tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ refinedLeafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ chainLeafTail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 6
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 6)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ refinedLeafExceptions) (hpos : 3 ≤ 2 ^ s * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 53 ^ j : ℕ) : ℚ) / (((2 ^ s * 53 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 6 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 53 ^ j - 1 := by omega
    apply hRex x hxR
    rw [hx']
    exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
  have h1 := hL (j := 1) (s := 33) (by decide) (fun _ => small_chain_leaf_1) (by decide)
  have h2 := hL (j := 2) (s := 23) (by decide) (fun _ => small_chain_leaf_2) (by decide)
  have h3 := hL (j := 3) (s := 22) (by decide) (fun _ => small_chain_leaf_3) (by decide)
  have h4 := hL (j := 4) (s := 15) (by decide) (fun _ => small_chain_leaf_4) (by decide)
  have h5 := hL (j := 5) (s := 11) (by decide) (fun _ => small_chain_leaf_5) (by decide)
  have h6 : ∏ x ∈ D 6, ratio x ≤ (53 : ℚ) ^ 6 / ((53 : ℚ) ^ 6 - 3) := by
    apply zleaf_bound (z := 53) (by decide) 6 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 6 = 6 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5 h6
  have h56 := mul_le_mul h5 h6 (hn 6) (by norm_num)
  have h456 := mul_le_mul h4 h56 (mul_nonneg (hn 5) (hn 6)) (by norm_num)
  have h3456 := mul_le_mul h3 h456 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6))) (by norm_num)
  have h23456 := mul_le_mul h2 h3456
    (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6)))) (by norm_num)
  have h := mul_le_mul h1 h23456
    (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6))))) (by norm_num)
  norm_num [chainLeafTail] at h ⊢
  exact h

/-- A bound for weighted 53-leaves with the refined finite exceptions and tail. -/
private theorem chain_leaf_cap_for_weight (β : ℕ → ℚ) {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ refinedLeafExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ refinedLeafExceptions, β p) * chainLeafTail := by
  have hr (p : ℕ) (hp : p ∈ T.filter (fun p => p ∉ refinedLeafExceptions)) : p ∈ T :=
    (Finset.mem_filter.mp hp).1
  have htail := chain_leaf_tail_bound (fun p hp => (hTp p (hr p hp)).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
    obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq
      (M := p + 1) (z := 53) (by omega) (hf p (hr p hp)).2
    have hpodd := (hTp p (hr p hp)).1.odd_of_ne_two (hTp p (hr p hp)).2
    have hkp : 1 ≤ k := by
      by_contra! hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at he
      have hodd : Odd (53 ^ j) := Odd.pow (by decide : Odd (53 : ℕ))
      rw [← he] at hodd
      rcases hpodd with ⟨u, hu⟩
      rcases hodd with ⟨v, hv⟩
      omega
    have hjp : 1 ≤ j := by
      by_contra! hj
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at he
      have hd := (hf p (hr p hp)).1
      rw [he] at hd
      have h53 : Nat.Prime 53 := by norm_num
      exact (by decide : ¬ (53 : ℕ) = 2)
        ((Nat.prime_dvd_prime_iff_eq h53 Nat.prime_two).mp (h53.dvd_of_dvd_pow hd))
    exact ⟨k, j, hkp, hjp, he⟩)

  exact (split_product β hβ hD).trans
    (mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))



private def unitaryFactor (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def lastSourceWeight (q bound : ℕ) : ℚ := unitaryFactor q * ratio bound

private def source13891081Weight : ℚ :=
  unitaryFactor 13891081 * lastSourceWeight 1778058367 451626825217

private def source6945541Weight : ℚ := unitaryFactor 6945541 * source13891081Weight

private def source3472771Weight : ℚ := unitaryFactor 3472771 * source6945541Weight

private def source16381Weight : ℚ := unitaryFactor 16381 * source3472771Weight

private def source1048573Weight : ℚ :=
  unitaryFactor 1048573 * lastSourceWeight 2147477503 545459285761

private def source1724413Weight : ℚ :=
  unitaryFactor 1724413 * lastSourceWeight 1462302223 371424764641

private def source862207Weight : ℚ := unitaryFactor 862207 * source1724413Weight

private def source421Weight : ℚ := unitaryFactor 421 * source862207Weight

private def noSmallWeight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else
  if p = 5 then unitaryFactor p else
  if p = 7 then unitaryFactor 7 * unitaryFactor 13 else
  if p = 13 then unitaryFactor p else
  if p = 31 then 1 else
  if p = 127 then unitaryFactor 127 * lastSourceWeight 430783 20000000000 else
  if p = 211 then unitaryFactor 211 * source421Weight else
  if p = 421 then source421Weight else
  if p = 3391 then unitaryFactor 3391 * lastSourceWeight 1736191 20000000000 else
  if p = 8191 then unitaryFactor 8191 * source16381Weight else
  if p = 13567 then lastSourceWeight p 20000000000 else
  if p = 16381 then source16381Weight else
  if p = 131071 then 1 else
  if p = 430783 then lastSourceWeight p 20000000000 else
  if p = 524287 then unitaryFactor 524287 * source1048573Weight else
  if p = 862207 then source862207Weight else
  if p = 1048573 then source1048573Weight else
  if p = 1438207 then unitaryFactor 1438207 * lastSourceWeight 304899883 77444570281 else
  if p = 1724413 then source1724413Weight else
  if p = 1736191 then lastSourceWeight p 20000000000 else
  if p = 3472771 then source3472771Weight else
  if p = 6945541 then source6945541Weight else
  if p = 13891081 then source13891081Weight else
  if p = 92045311 then 1 else
  if p = 152450047 then 1 else
  if p = 252495391 then 1 else
  if p = 304899883 then lastSourceWeight p 77444570281 else
  if p = 1462302223 then lastSourceWeight p 371424764641 else
  if p = 1778058367 then lastSourceWeight p 451626825217 else
  if p = 2147477503 then lastSourceWeight p 545459285761 else
  if p = 2944909171 then lastSourceWeight p 748006929433 else
  ratio p

private theorem noSmallWeight_bounds {p : ℕ}
    (hp : 2 ≤ p) (hn : p ∉ ({31, 131071, 92045311, 152450047, 252495391} : Finset ℕ)) :
    1 + 1 / (p : ℚ) ≤ noSmallWeight p ∧ noSmallWeight p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p; decide +kernel
  by_cases h5 : p = 5
  · subst p; decide +kernel
  by_cases h7 : p = 7
  · subst p; decide +kernel
  by_cases h13 : p = 13
  · subst p; decide +kernel
  by_cases h31 : p = 31
  · subst p; exact (hn (by decide)).elim
  by_cases h127 : p = 127
  · subst p; decide +kernel
  by_cases h211 : p = 211
  · subst p; decide +kernel
  by_cases h421 : p = 421
  · subst p; decide +kernel
  by_cases h3391 : p = 3391
  · subst p; decide +kernel
  by_cases h8191 : p = 8191
  · subst p; decide +kernel
  by_cases h13567 : p = 13567
  · subst p; decide +kernel
  by_cases h16381 : p = 16381
  · subst p; decide +kernel
  by_cases h131071 : p = 131071
  · subst p; exact (hn (by decide)).elim
  by_cases h430783 : p = 430783
  · subst p; decide +kernel
  by_cases h524287 : p = 524287
  · subst p; decide +kernel
  by_cases h862207 : p = 862207
  · subst p; decide +kernel
  by_cases h1048573 : p = 1048573
  · subst p; decide +kernel
  by_cases h1438207 : p = 1438207
  · subst p; decide +kernel
  by_cases h1724413 : p = 1724413
  · subst p; decide +kernel
  by_cases h1736191 : p = 1736191
  · subst p; decide +kernel
  by_cases h3472771 : p = 3472771
  · subst p; decide +kernel
  by_cases h6945541 : p = 6945541
  · subst p; decide +kernel
  by_cases h13891081 : p = 13891081
  · subst p; decide +kernel
  by_cases h92045311 : p = 92045311
  · subst p; exact (hn (by decide)).elim
  by_cases h152450047 : p = 152450047
  · subst p; exact (hn (by decide)).elim
  by_cases h252495391 : p = 252495391
  · subst p; exact (hn (by decide)).elim
  by_cases h304899883 : p = 304899883
  · subst p; decide +kernel
  by_cases h1462302223 : p = 1462302223
  · subst p; decide +kernel
  by_cases h1778058367 : p = 1778058367
  · subst p; decide +kernel
  by_cases h2147477503 : p = 2147477503
  · subst p; decide +kernel
  by_cases h2944909171 : p = 2944909171
  · subst p; decide +kernel
  simp only [noSmallWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381, if_neg h131071,
    if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207, if_neg h1724413,
    if_neg h1736191, if_neg h3472771, if_neg h6945541, if_neg h13891081, if_neg h92045311,
    if_neg h152450047, if_neg h252495391, if_neg h304899883, if_neg h1462302223, if_neg h1778058367,
    if_neg h2147477503, if_neg h2944909171]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem no_small_mersenne_weights :
    ∀ p ∈ mersenneExceptions, 1 ≤ noSmallWeight p := by
  decide +kernel

private theorem no_small_leaf_weights :
    ∀ p ∈ refinedLeafExceptions, 1 ≤ noSmallWeight p := by
  decide +kernel

private theorem no_small_products_lt_two :
    (1 + 1 / (2 : ℚ) ^ 42) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, noSmallWeight p) * (536870912 / 536870911)) *
        ((∏ p ∈ refinedLeafExceptions, noSmallWeight p) * chainLeafTail)) < 2 := by
  decide +kernel

set_option maxHeartbeats 4500000 in
/-- The complete 8191 core requires one of the three small extras under the H2
exponent conditions. The earlier cutoff permits only one. -/
theorem exists_small_extra_of_complete_8191_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (h3div : 3 ∣ m / 2) (h20 : m % 20 ≠ 10)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) : ∃ p ∈ smallExtraComplete8191, p ∈ P := by
  classical
  by_contra! hn
  have hCore := complete8191SourceChainCore_subset hP hzP E hm4 hm (by omega) h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  obtain ⟨hcut, hn46019263, hn92045311⟩ :=
    additional_prime_ge_130634420_of_complete_8191_1048573 hP hzP E hm4 hm (by omega) h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  have hm42 : 42 ≤ m := by
    obtain ⟨k,hk⟩ := h3div
    omega
  have hNoLow {q : ℕ} (h : q < 130634420) (hn : q ∉ complete8191SourceChainCore) : q ∉ P :=
    fun hp => (not_le_of_gt h) (hcut q hp hn)
  have hn31 := hNoLow (q := 31) (by decide) (by decide)
  have hn131071 := hNoLow (q := 131071) (by decide) (by decide)
  have hn152450047 := hn 152450047 (by decide)
  have hn222232447 := hn 222232447 (by decide)
  have hn252495391 := hn 252495391 (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ noSmallWeight p ∧ noSmallWeight p ≤ ratio p := by
    intro p hp
    refine noSmallWeight_bounds (hP p hp).1.two_le ?_
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> contradiction
  have hSources {q p : ℕ} (hqT : q ∈ sourceClosureTargets) (hq : q ∈ P)
      (hp : p ∈ P) (hd : q ∣ p + 1) :
      p ∈ sourceClosureExceptions q ∨ q * sourceClosureThreshold q - 1 ≤ p :=
    supplier_cases_after_complete8191_source_chain hP E hm4 h3div hCore hcut hqT hq hp hd
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      noSmallWeight c ≠ ratio c → (1 + 1 / (c : ℚ)) * noSmallWeight p ≤ noSmallWeight c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      decide +kernel
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h13 : c = 13
    · subst c
      exact (three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3div).elim
    by_cases h7 : c = 7
    · subst c
      have hEq := F3 7 (hP 7 hc).1 (by decide) (by decide) p hp 13
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h127 : c = 127
    · subst c
      have hEq := F3 127 (hP 127 hc).1 (by decide) (by decide) p hp 430783
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h211 : c = 211
    · subst c
      have hEq := F3 211 (hP 211 hc).1 (by decide) (by decide) p hp 421
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h421 : c = 421
    · subst c
      have hEq := F3 421 (hP 421 hc).1 (by decide) (by decide) p hp 862207
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h3391 : c = 3391
    · subst c
      have hEq := F3 3391 (hP 3391 hc).1 (by decide) (by decide) p hp 1736191
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h8191 : c = 8191
    · subst c
      have hEq := F3 8191 (hP 8191 hc).1 (by decide) (by decide) p hp 16381
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h16381 : c = 16381
    · subst c
      have hEq := F3 16381 (hP 16381 hc).1 (by decide) (by decide) p hp 3472771
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h524287 : c = 524287
    · subst c
      have hEq := F3 524287 (hP 524287 hc).1 (by decide) (by decide) p hp 1048573
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h862207 : c = 862207
    · subst c
      have hEq := F3 862207 (hP 862207 hc).1 (by decide) (by decide) p hp 1724413
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h3472771 : c = 3472771
    · subst c
      have hEq := F3 3472771 (hP 3472771 hc).1 (by decide) (by decide) p hp 6945541
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h6945541 : c = 6945541
    · subst c
      have hEq := F3 6945541 (hP 6945541 hc).1 (by decide) (by decide) p hp 13891081
        (hCore (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h13567 : c = 13567
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ ({46019263} : Finset ℕ) ∨ 20000010121 ≤ p at hs
      have hf := hs.resolve_left (fun h => hn46019263 (Finset.mem_singleton.mp h ▸ hp))
      exact far_step (c := 13567) (N := 20000000000) (by decide) ((by decide : 20000000000 ≤ 20000010121).trans hf)
        hwp (by decide +kernel)
    by_cases h430783 : c = 430783
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 20000393123 ≤ p at hs
      exact far_step (c := 430783) (N := 20000000000) (by decide)
        ((by decide : 20000000000 ≤ 20000393123).trans (hs.resolve_left (Finset.notMem_empty _))) hwp (by decide +kernel)
    by_cases h1736191 : c = 1736191
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ ({222232447} : Finset ℕ) ∨ 20000920319 ≤ p at hs
      have hf := hs.resolve_left (fun h => hn222232447 (Finset.mem_singleton.mp h ▸ hp))
      exact far_step (c := 1736191) (N := 20000000000) (by decide) ((by decide : 20000000000 ≤ 20000920319).trans hf)
        hwp (by decide +kernel)
    by_cases h1048573 : c = 1048573
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ ({2147477503} : Finset ℕ) ∨ 4296003580 ≤ p at hs
      simp only [Finset.mem_singleton] at hs
      rcases hs with rfl | hf
      · decide +kernel
      · exact far_step (c := 1048573) (N := 4296003580) (by decide) hf hwp (by decide +kernel)
    by_cases h1438207 : c = 1438207
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ ({304899883} : Finset ℕ) ∨ 611237974 ≤ p at hs
      simp only [Finset.mem_singleton] at hs
      rcases hs with rfl | hf
      · decide +kernel
      · exact far_step (c := 1438207) (N := 611237974) (by decide) hf hwp (by decide +kernel)
    by_cases h1724413 : c = 1724413
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ ({1462302223} : Finset ℕ) ∨ 2926328860 ≤ p at hs
      simp only [Finset.mem_singleton] at hs
      rcases hs with rfl | hf
      · decide +kernel
      · exact far_step (c := 1724413) (N := 2926328860) (by decide) hf hwp (by decide +kernel)
    by_cases h13891081 : c = 13891081
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ ({1778058367, 2944909171} : Finset ℕ) ∨ 3570007816 ≤ p at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with (rfl | rfl) | hf
      · decide +kernel
      · decide +kernel
      · exact far_step (c := 13891081) (N := 3570007816) (by decide) hf hwp (by decide +kernel)
    by_cases h304899883 : c = 304899883
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 77444570281 ≤ p at hs
      exact far_step (c := 304899883) (N := 77444570281) (by decide)
        (hs.resolve_left (Finset.notMem_empty _)) hwp (by decide +kernel)
    by_cases h1462302223 : c = 1462302223
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 371424764641 ≤ p at hs
      exact far_step (c := 1462302223) (N := 371424764641) (by decide)
        (hs.resolve_left (Finset.notMem_empty _)) hwp (by decide +kernel)
    by_cases h1778058367 : c = 1778058367
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 451626825217 ≤ p at hs
      exact far_step (c := 1778058367) (N := 451626825217) (by decide)
        (hs.resolve_left (Finset.notMem_empty _)) hwp (by decide +kernel)
    by_cases h2944909171 : c = 2944909171
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 748006929433 ≤ p at hs
      exact far_step (c := 2944909171) (N := 748006929433) (by decide)
        (hs.resolve_left (Finset.notMem_empty _)) hwp (by decide +kernel)
    by_cases h2147477503 : c = 2147477503
    · subst c
      have hs := hSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 545459285761 ≤ p at hs
      exact far_step (c := 2147477503) (N := 545459285761) (by decide)
        (hs.resolve_left (Finset.notMem_empty _)) hwp (by decide +kernel)
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h131071 : c ≠ 131071 := fun h => hn131071 (h ▸ hc)
    have h92045311 : c ≠ 92045311 := fun h => hn92045311 (h ▸ hc)
    have h152450047 : c ≠ 152450047 := fun h => hn152450047 (h ▸ hc)
    have h252495391 : c ≠ 252495391 := fun h => hn252495391 (h ▸ hc)
    exact (hne (by simp only [noSmallWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
      if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381,
      if_neg h131071, if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207,
      if_neg h1724413, if_neg h1736191, if_neg h3472771, if_neg h6945541, if_neg h13891081,
      if_neg h92045311, if_neg h152450047, if_neg h252495391, if_neg h304899883, if_neg h1462302223,
      if_neg h1778058367, if_neg h2147477503, if_neg h2944909171])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (noSmallWeight) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ noSmallWeight x ∧ noSmallWeight x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, noSmallWeight p) * (536870912 / 536870911)
  let D := (∏ p ∈ refinedLeafExceptions, noSmallWeight p) * chainLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), noSmallWeight x ≤ C := by
    apply mersenne_product_sharp (noSmallWeight)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact no_small_mersenne_weights
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), noSmallWeight x ≤ D := by
    apply chain_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact no_small_leaf_weights
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (no_small_mersenne_weights p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (no_small_leaf_weights p hp))
    (by norm_num [chainLeafTail])
  have hX : ∏ x ∈ L, noSmallWeight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm42 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) no_small_products_lt_two
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


end OMA.Erdos1052Z53With421.Branch8191
