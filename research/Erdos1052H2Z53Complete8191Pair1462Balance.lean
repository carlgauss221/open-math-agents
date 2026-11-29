import Erdos1052H2Z53Complete8191Pair1462Sources
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B
    zleaf_bound B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

open private ratio shifted_fiber_bound split_product from Erdos1052H2Z53Without6781
open private small_chain_leaf_1 small_chain_leaf_2 small_chain_leaf_3 small_chain_leaf_4 small_chain_leaf_5
  from Erdos1052H2Z53Complete8191RequiresSmallExtra
open private mersenne_product_without_2147483647 from Erdos1052H2Z53Complete8191NextAfter152450047
open private all_pair_core_primes_present pair_core_abundancy from Erdos1052H2Z53Complete8191Pair1462Sources

private theorem small_pair_leaf_1 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 34)
    (hp : (2 ^ k * 53 ^ 1 - 1).Prime) : 2 ^ k * 53 ^ 1 - 1 ∈ refinedLeafExceptions := by
  by_cases hOld : k ≤ 33
  · exact small_chain_leaf_1 hk hOld hp
  have hLo : 34 ≤ k := by omega
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim

private theorem small_pair_leaf_2 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 26)
    (hp : (2 ^ k * 53 ^ 2 - 1).Prime) : 2 ^ k * 53 ^ 2 - 1 ∈ refinedLeafExceptions := by
  by_cases hOld : k ≤ 23
  · exact small_chain_leaf_2 hk hOld hp
  have hLo : 24 ≤ k := by omega
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

private theorem small_pair_leaf_3 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 25)
    (hp : (2 ^ k * 53 ^ 3 - 1).Prime) : 2 ^ k * 53 ^ 3 - 1 ∈ refinedLeafExceptions := by
  by_cases hOld : k ≤ 22
  · exact small_chain_leaf_3 hk hOld hp
  have hLo : 23 ≤ k := by omega
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

private theorem small_pair_leaf_4 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 19)
    (hp : (2 ^ k * 53 ^ 4 - 1).Prime) : 2 ^ k * 53 ^ 4 - 1 ∈ refinedLeafExceptions := by
  by_cases hOld : k ≤ 15
  · exact small_chain_leaf_4 hk hOld hp
  have hLo : 16 ≤ k := by omega
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim

private theorem small_pair_leaf_6 {k : ℕ} (hk : 1 ≤ k) (hs : k ≤ 10)
    (hp : (2 ^ k * 53 ^ 6 - 1).Prime) : 2 ^ k * 53 ^ 6 - 1 ∈ refinedLeafExceptions := by
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 8807) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 2017) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
private def pairLeafTail : ℚ :=
  (910533066752 / 910533066750) * ((188508798976 / 188508798974) * ((4995483172864 / 4995483172862) * ((4136884502528 / 4136884502526) * ((856464369664 / 856464369662) * ((22696305796096 / 22696305796094) * ((53 ^ 7 / (53 ^ 7 - 3))))))))

private theorem pair_leaf_tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ refinedLeafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ pairLeafTail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 7
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 7)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ refinedLeafExceptions) (hpos : 3 ≤ 2 ^ s * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 53 ^ j : ℕ) : ℚ) / (((2 ^ s * 53 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 7 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 53 ^ j - 1 := by omega
    apply hRex x hxR
    rw [hx']
    exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
  have h1 := hL (j := 1) (s := 34) (by decide) (fun _ => small_pair_leaf_1) (by decide)
  have h2 := hL (j := 2) (s := 26) (by decide) (fun _ => small_pair_leaf_2) (by decide)
  have h3 := hL (j := 3) (s := 25) (by decide) (fun _ => small_pair_leaf_3) (by decide)
  have h4 := hL (j := 4) (s := 19) (by decide) (fun _ => small_pair_leaf_4) (by decide)
  have h5 := hL (j := 5) (s := 11) (by decide) (fun _ => small_chain_leaf_5) (by decide)
  have h6 := hL (j := 6) (s := 10) (by decide) (fun _ => small_pair_leaf_6) (by decide)
  have h7 : ∏ x ∈ D 7, ratio x ≤ (53 : ℚ) ^ 7 / ((53 : ℚ) ^ 7 - 3) := by
    apply zleaf_bound (z := 53) (by decide) 7 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 7 = 7 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5 h6 h7
  have h67 := mul_le_mul h6 h7 (hn 7) (by norm_num)
  have h567 := mul_le_mul h5 h67 (mul_nonneg (hn 6) (hn 7)) (by norm_num)
  have h4567 := mul_le_mul h4 h567 (mul_nonneg (hn 5) (mul_nonneg (hn 6) (hn 7))) (by norm_num)
  have h34567 := mul_le_mul h3 h4567 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (hn 7)))) (by norm_num)
  have h234567 := mul_le_mul h2 h34567 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (hn 7))))) (by norm_num)
  have h := mul_le_mul h1 h234567 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (hn 7)))))) (by norm_num)
  norm_num [pairLeafTail] at h ⊢
  exact h

/-- A bound for weighted 53-leaves with the refined finite exceptions and tail. -/
private theorem pair_leaf_cap_for_weight (β : ℕ → ℚ) {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ refinedLeafExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ refinedLeafExceptions, β p) * pairLeafTail := by
  have hr (p : ℕ) (hp : p ∈ T.filter (fun p => p ∉ refinedLeafExceptions)) : p ∈ T :=
    (Finset.mem_filter.mp hp).1
  have htail := pair_leaf_tail_bound (fun p hp => (hTp p (hr p hp)).1)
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




/-- The next four possible small sources once the pair 1462302223, 2944909171 is present. -/
def nextCandidatesAfter1462302223And2944909171 : Finset ℕ :=
  {23556639487, 28451979781, 38722222303, 46755463687}

private def unitaryFactor (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def farWeight (p bound : ℕ) : ℚ := unitaryFactor p * ratio bound

private def source13891081Weight : ℚ :=
  unitaryFactor 13891081 * farWeight 2944909171 748006929433

private def source6945541Weight : ℚ := unitaryFactor 6945541 * source13891081Weight

private def source3472771Weight : ℚ := unitaryFactor 3472771 * source6945541Weight

private def source16381Weight : ℚ := unitaryFactor 16381 * source3472771Weight

private def source1048573Weight : ℚ := farWeight 1048573 200000000000

private def source1724413Weight : ℚ :=
  unitaryFactor 1724413 * farWeight 1462302223 371424764641

private def source862207Weight : ℚ := unitaryFactor 862207 * source1724413Weight

private def source421Weight : ℚ := unitaryFactor 421 * source862207Weight

private def pairWeight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else
  if p = 5 then unitaryFactor p else
  if p = 7 then unitaryFactor 7 * unitaryFactor 13 else
  if p = 13 then unitaryFactor p else
  if p = 31 then 1 else
  if p = 127 then unitaryFactor 127 * farWeight 430783 1000000000000 else
  if p = 211 then unitaryFactor 211 * source421Weight else
  if p = 421 then source421Weight else
  if p = 3391 then unitaryFactor 3391 * farWeight 1736191 1000000000000 else
  if p = 8191 then unitaryFactor 8191 * source16381Weight else
  if p = 13567 then farWeight p 300000000000 else
  if p = 16381 then source16381Weight else
  if p = 131071 then 1 else
  if p = 430783 then farWeight p 1000000000000 else
  if p = 524287 then unitaryFactor 524287 * source1048573Weight else
  if p = 862207 then source862207Weight else
  if p = 1048573 then source1048573Weight else
  if p = 1438207 then farWeight p 1000000000000 else
  if p = 1724413 then source1724413Weight else
  if p = 1736191 then farWeight p 1000000000000 else
  if p = 3472771 then source3472771Weight else
  if p = 6945541 then source6945541Weight else
  if p = 13891081 then source13891081Weight else
  if p = 92045311 then 1 else
  if p = 152450047 then farWeight p 4995483140095 else
  if p = 252495391 then 1 else
  if p = 1462302223 then farWeight p 371424764641 else
  if p = 2944909171 then farWeight p 748006929433 else
  ratio p

private theorem pairWeight_bounds {p : ℕ}
    (hp : 2 ≤ p) (hn : p ∉ ({31, 131071, 92045311, 252495391} : Finset ℕ)) :
    1 + 1 / (p : ℚ) ≤ pairWeight p ∧ pairWeight p ≤ ratio p := by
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
  · subst p; decide +kernel
  by_cases h252495391 : p = 252495391
  · subst p; exact (hn (by decide)).elim
  by_cases h1462302223 : p = 1462302223
  · subst p; decide +kernel
  by_cases h2944909171 : p = 2944909171
  · subst p; decide +kernel
  simp only [pairWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381, if_neg h131071,
    if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207, if_neg h1724413,
    if_neg h1736191, if_neg h3472771, if_neg h6945541, if_neg h13891081, if_neg h92045311,
    if_neg h152450047, if_neg h252495391, if_neg h1462302223, if_neg h2944909171]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem pair_mersenne_weights :
    ∀ p ∈ mersenneExceptions, 1 ≤ pairWeight p := by
  decide +kernel

private theorem pair_leaf_weights :
    ∀ p ∈ refinedLeafExceptions, 1 ≤ pairWeight p := by
  decide +kernel

private theorem pair_cap_lt_two :
    (1 + 1 / (2 : ℚ) ^ 42) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, pairWeight p) * (549755813888 / 549755813887)) *
        ((∏ p ∈ refinedLeafExceptions, pairWeight p) * pairLeafTail)) < 2 := by
  decide +kernel

set_option maxHeartbeats 4500000 in
/-- In the 152450047 option with 1462302223 and 2944909171, at least one
further small source from the four candidates must be present. -/
theorem exists_next_source_after_1462302223_and_2944909171 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (h3div : 3 ∣ m / 2) (h20 : m % 20 ≠ 10)
    (hPair : coreAfter1462302223And2944909171 ⊆ P) :
    ∃ p ∈ nextCandidatesAfter1462302223And2944909171, p ∈ P := by
  classical
  by_contra! hn
  have hCore := all_pair_core_primes_present hPair
  have hCore152 : coreAfter152450047 ⊆ P := by
    intro p hp
    exact hPair (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
  have h1462 := hPair (by decide : 1462302223 ∈ coreAfter1462302223And2944909171)
  have h2944 := hPair (by decide : 2944909171 ∈ coreAfter1462302223And2944909171)
  have hcutPair := (next_pair_cutoffs_after_152450047 hP E hCore152 h1462 h2944
    (by decide) (by decide) (by decide)).2.1
  have hz : Nat.Prime 53 := by norm_num
  have hcut : ∀ a ∈ P, a ∉ complete8191SourceChainCore → 130634420 ≤ a := by
    intro a ha haC
    exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 130634419) hP hz E hCore
      pair_core_abundancy a ha haC)
  have hm42 : 42 ≤ m := by
    obtain ⟨k,hk⟩ := h3div
    omega
  have hNoLow {q : ℕ} (h : q < 13888408228) (hn : q ∉ coreAfter1462302223And2944909171) : q ∉ P :=
    fun hp => (not_le_of_gt h) (hcutPair q hp hn)
  have hn31 := hNoLow (q := 31) (by decide) (by decide)
  have hn131071 := hNoLow (q := 131071) (by decide) (by decide)
  have hn92045311 := hNoLow (q := 92045311) (by decide) (by decide)
  have hn252495391 := hNoLow (q := 252495391) (by decide) (by decide)
  have hn46019263 := hNoLow (q := 46019263) (by decide) (by decide)
  have hn304899883 := hNoLow (q := 304899883) (by decide) (by decide)
  have hn222232447 := hNoLow (q := 222232447) (by decide) (by decide)
  have hn2147477503 := hNoLow (q := 2147477503) (by decide) (by decide)
  have hn2147483647 := hNoLow (q := 2147483647) (by decide) (by decide)
  have hn23556639487 := hn 23556639487 (by decide)
  have hn28451979781 := hn 28451979781 (by decide)
  have hn38722222303 := hn 38722222303 (by decide)
  have hn46755463687 := hn 46755463687 (by decide)

  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ pairWeight p ∧ pairWeight p ≤ ratio p := by
    intro p hp
    refine pairWeight_bounds (hP p hp).1.two_le ?_
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> contradiction
  have hCloseSources {q p : ℕ} (hqT : q ∈ sourceClosureTargets) (hq : q ∈ P)
      (hp : p ∈ P) (hd : q ∣ p + 1) :
      p ∈ sourceClosureExceptions q ∨ q * sourceClosureThreshold q - 1 ≤ p :=
    supplier_cases_after_complete8191_source_chain hP E hm4 h3div hCore hcut hqT hq hp hd
  have hExtendedSources {q p : ℕ} (hqT : q ∈ testedAfter152450047) (hq : q ∈ P)
      (hp : p ∈ P) (hd : q ∣ p + 1) :
      p ∈ sourceExceptionsAfter152450047 q ∨ q * 32768 - 1 ≤ p :=
    source_cases_with_extended_cofactor_after_152450047 hP E hm4 h3div hCore hcut hqT hq hp hd
  have hPairSources {q p : ℕ} (hqT : q ∈ pair1462SourceTargets) (hq : q ∈ P)
      (hp : p ∈ P) (hd : q ∣ p + 1) :
      p ∈ pair1462SourceExceptions q ∨ q * pair1462SourceThreshold q - 1 ≤ p :=
    source_cases_after_1462302223_and_2944909171 hP E hm4 h3div hPair hqT hq hp hd
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      pairWeight c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * pairWeight p ≤ pairWeight c := by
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
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h127 : c = 127
    · subst c
      have hEq := F3 127 (hP 127 hc).1 (by decide) (by decide) p hp 430783
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h211 : c = 211
    · subst c
      have hEq := F3 211 (hP 211 hc).1 (by decide) (by decide) p hp 421
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h421 : c = 421
    · subst c
      have hEq := F3 421 (hP 421 hc).1 (by decide) (by decide) p hp 862207
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h3391 : c = 3391
    · subst c
      have hEq := F3 3391 (hP 3391 hc).1 (by decide) (by decide) p hp 1736191
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h8191 : c = 8191
    · subst c
      have hEq := F3 8191 (hP 8191 hc).1 (by decide) (by decide) p hp 16381
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h16381 : c = 16381
    · subst c
      have hEq := F3 16381 (hP 16381 hc).1 (by decide) (by decide) p hp 3472771
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h524287 : c = 524287
    · subst c
      have hEq := F3 524287 (hP 524287 hc).1 (by decide) (by decide) p hp 1048573
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h862207 : c = 862207
    · subst c
      have hEq := F3 862207 (hP 862207 hc).1 (by decide) (by decide) p hp 1724413
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h3472771 : c = 3472771
    · subst c
      have hEq := F3 3472771 (hP 3472771 hc).1 (by decide) (by decide) p hp 6945541
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h6945541 : c = 6945541
    · subst c
      have hEq := F3 6945541 (hP 6945541 hc).1 (by decide) (by decide) p hp 13891081
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h1724413 : c = 1724413
    · subst c
      have hEq := F3 1724413 (hP 1724413 hc).1 (by decide) (by decide) p hp 1462302223
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h13891081 : c = 13891081
    · subst c
      have hEq := F3 13891081 (hP 13891081 hc).1 (by decide) (by decide) p hp 2944909171
        (hPair (by decide)) hd (by decide)
      rw [hEq]
      decide +kernel
    by_cases h13567 : c = 13567
    · subst c
      have hs := hPairSources (by decide) hc hp hd
      change p ∈ ({46019263, 28451979781, 46755463687} : Finset ℕ) ∨ 300000002592 ≤ p at hs
      have hf := hs.resolve_left (fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact hn46019263 hp
        · exact hn28451979781 hp
        · exact hn46755463687 hp)
      exact far_step (c := 13567) (N := 300000000000) (by decide) ((by decide : 300000000000 ≤ 300000002592).trans hf) hwp (by decide +kernel)
    by_cases h430783 : c = 430783
    · subst c
      have hs := hPairSources (by decide) hc hp hd
      change p ∈ ({38722222303, 46755463687} : Finset ℕ) ∨ 1000000270964 ≤ p at hs
      have hf := hs.resolve_left (fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hn38722222303 hp
        · exact hn46755463687 hp)
      exact far_step (c := 430783) (N := 1000000000000) (by decide) ((by decide : 1000000000000 ≤ 1000000270964).trans hf) hwp (by decide +kernel)
    by_cases h1048573 : c = 1048573
    · subst c
      have hs := hPairSources (by decide) hc hp hd
      change p ∈ ({2147477503, 28451979781} : Finset ℕ) ∨ 200000619727 ≤ p at hs
      have hf := hs.resolve_left (fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hn2147477503 hp
        · exact hn28451979781 hp)
      exact far_step (c := 1048573) (N := 200000000000) (by decide) ((by decide : 200000000000 ≤ 200000619727).trans hf) hwp (by decide +kernel)
    by_cases h1438207 : c = 1438207
    · subst c
      have hs := hPairSources (by decide) hc hp hd
      change p ∈ ({304899883} : Finset ℕ) ∨ 1000001147376 ≤ p at hs
      have hf := hs.resolve_left (fun h => hn304899883 (Finset.mem_singleton.mp h ▸ hp))
      exact far_step (c := 1438207) (N := 1000000000000) (by decide) ((by decide : 1000000000000 ≤ 1000001147376).trans hf) hwp (by decide +kernel)
    by_cases h1736191 : c = 1736191
    · subst c
      have hs := hPairSources (by decide) hc hp hd
      change p ∈ ({222232447, 23556639487} : Finset ℕ) ∨ 1000000875033 ≤ p at hs
      have hf := hs.resolve_left (fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hn222232447 hp
        · exact hn23556639487 hp)
      exact far_step (c := 1736191) (N := 1000000000000) (by decide) ((by decide : 1000000000000 ≤ 1000000875033).trans hf) hwp (by decide +kernel)
    by_cases h152450047 : c = 152450047
    · subst c
      have hs := hExtendedSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 4995483140095 ≤ p at hs
      have hf := hs.resolve_left (Finset.notMem_empty _)
      exact far_step (c := 152450047) (N := 4995483140095) (by decide) hf hwp (by decide +kernel)
    by_cases h1462302223 : c = 1462302223
    · subst c
      have hs := hCloseSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 371424764641 ≤ p at hs
      have hf := hs.resolve_left (Finset.notMem_empty _)
      exact far_step (c := 1462302223) (N := 371424764641) (by decide) hf hwp (by decide +kernel)
    by_cases h2944909171 : c = 2944909171
    · subst c
      have hs := hCloseSources (by decide) hc hp hd
      change p ∈ (∅ : Finset ℕ) ∨ 748006929433 ≤ p at hs
      have hf := hs.resolve_left (Finset.notMem_empty _)
      exact far_step (c := 2944909171) (N := 748006929433) (by decide) hf hwp (by decide +kernel)
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h131071 : c ≠ 131071 := fun h => hn131071 (h ▸ hc)
    have h92045311 : c ≠ 92045311 := fun h => hn92045311 (h ▸ hc)
    have h252495391 : c ≠ 252495391 := fun h => hn252495391 (h ▸ hc)
    exact (hne (by simp only [pairWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
      if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381,
      if_neg h131071, if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207,
      if_neg h1724413, if_neg h1736191, if_neg h3472771, if_neg h6945541, if_neg h13891081,
      if_neg h92045311, if_neg h152450047, if_neg h252495391, if_neg h1462302223,
      if_neg h2944909171])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (pairWeight) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ pairWeight x ∧ pairWeight x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, pairWeight p) * (549755813888 / 549755813887)
  let D := (∏ p ∈ refinedLeafExceptions, pairWeight p) * pairLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), pairWeight x ≤ C := by
    apply mersenne_product_without_2147483647 pairWeight
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro hx
      exact hn2147483647 (hLP (Finset.mem_filter.mp hx).1)
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact pair_mersenne_weights
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), pairWeight x ≤ D := by
    apply pair_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact pair_leaf_weights
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (pair_mersenne_weights p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (pair_leaf_weights p hp))
    (by norm_num [pairLeafTail])
  have hX : ∏ x ∈ L, pairWeight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm42 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) pair_cap_lt_two
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


end OMA.Erdos1052Z53With421.Branch8191
