import Erdos1052H2Z41SharedSourceBounds
import Erdos1052H2Z41LargePureLeafCap

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 kk_le lower_kill)
open private ratio from Erdos1052H2Z41With26407Cap
open private cofactor_exponents_below from Erdos1052H2Z41LeafSources

set_option maxHeartbeats 1000000 in
private theorem pure_prime_large {i j : ℕ} (hi : 1 ≤ i)
    (hp : (2 ^ i * 41 ^ j - 1).Prime)
    (hlo : 14825182783 ≤ 2 ^ i * 41 ^ j - 1) : 1000000000000 ≤ 2 ^ i * 41 ^ j - 1 := by
  by_contra! hsmall
  have hlt : 2 ^ i * 41 ^ j < 1000000000001 := by clear * - hsmall; omega
  obtain ⟨hi', hj'⟩ := cofactor_exponents_below (k := 40) (l := 8) hlt (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hlo <;> norm_num at hsmall
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17179869183) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 34359738367) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 68719476735) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 223 ∣ 137438953471) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 274877906943) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 549755813887) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22011707391) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 107687 ∣ 44023414783) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 88046829567) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 176093659135) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 352187318271) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 37 ∣ 704374636543) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 28202500095) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 193 ∣ 56405000191) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 112810000383) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 225620000767) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 451240001535) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 902480003071) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 18067226623) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 36134453247) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 72268906495) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 144537812991) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 289075625983) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 578151251967) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 1289 ∣ 23148634111) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 46297268223) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 92594536447) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 185189072895) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 337 ∣ 370378145791) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 740756291583) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14829593727) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 29659187455) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 59318374911) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 163 ∣ 118636749823) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 237273499647) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 474546999295) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 949093998591) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 19000416963) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 38000833927) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 76001667855) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19559 ∣ 152003335711) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 304006671423) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 448999 ∣ 608013342847) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 389508547761) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 779017095523) (by decide) (by decide) hp

private def assignedOdd (b : SharedSourceCase) : Finset ℕ :=
  let base := ({3, 7, 13, 127, 163, 1303, 3301, 8191, 131071, 524287, 1048447, 4194271,
    33554167, 26407} : Finset ℕ)
  match b with
  | .base | .with7414796863 => base
  | .with1762131967 | .with1762131967And7414796863 => insert 3361 base
  | .with1762131967And2751458011 => insert 3361 (insert 16777183 base)

private def knownSuppliers (b : SharedSourceCase) : Finset ℕ :=
  let base := ({5, 13, 1303, 3301, 26407, 166783, 1048447, 2096893, 4194271, 16777183,
    33554167, 1772129775937} : Finset ℕ)
  match b with
  | .base | .with7414796863 => base
  | .with1762131967 | .with1762131967And7414796863 => insert 1762131967 base
  | .with1762131967And2751458011 => insert 1762131967 (insert 2751458011 base)

private def supplierMinimum (b : SharedSourceCase) (q : ℕ) : ℕ :=
  if q = 1772129775937 then 3544259551873
  else if b = .with1762131967And2751458011 then
    if q = 1762131967 then 5924287673053
    else if q = 2751458011 then 22539944026111
    else if q = 2096893 then 699452210437
    else sharedSourceCutoff b
  else sharedSourceCutoff b

private def supplierProduct (b : SharedSourceCase) : ℚ :=
  ∏ q ∈ unassignedWithSharedSource b, ratio (supplierMinimum b q)

private theorem supplierMinimum_pos (b : SharedSourceCase) (q : ℕ) :
    1 < supplierMinimum b q := by
  unfold supplierMinimum
  split <;> try decide
  split
  · split <;> try decide
    split <;> try decide
    split <;> try decide
    cases b <;> decide
  · cases b <;> decide

private theorem ratio_one_le {p : ℕ} (hp : 1 < p) : 1 ≤ ratio p := by
  unfold ratio
  have h : (1 : ℚ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith

private theorem ratio_le_of_le {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) : ratio b ≤ ratio a := by
  unfold ratio
  have ha' : (1 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hb' : (1 : ℚ) < b := ha'.trans_le hab'
  rw [div_le_div_iff₀ (sub_pos.mpr hb') (sub_pos.mpr ha')]
  nlinarith

set_option maxHeartbeats 3000000 in
private theorem numeric_cap (b : SharedSourceCase) :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ coreWithSharedSource b, (1 + 1 / (p : ℚ))) *
      (supplierProduct b * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  cases b <;> norm_num [coreWithSharedSource, sharedSourceCore,
    coreWith33554167, coreWith131071, supplierProduct, unassignedWithSharedSource, sharedSourceCutoff, supplierMinimum,
    ratio, Finset.prod_insert, Finset.prod_singleton]
  all_goals (simp; norm_num)

set_option maxHeartbeats 3000000 in
/-- Every one of the five indicated configurations of the shared-source core is impossible. -/
theorem impossible_configurations_of_shared_source {m e : ℕ} {P : Finset ℕ} (b : SharedSourceCase)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWithSharedSource b ⊆ P)
    (hSmall : ∀ q ∈ smallPrimesWithSharedSource, q ∈ P → q ∈ coreWithSharedSource b) : False := by
  classical
  let S := coreWithSharedSource b
  let R := P \ S
  have hOldCore : coreWith131071 ⊆ P := by
    have hs : coreWith131071 ⊆ S := by cases b <;> decide
    exact hs.trans hCore
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hROut (p : ℕ) (hp : p ∈ R) : p ∉ S := (Finset.mem_sdiff.mp hp).2
  have hRlarge (p : ℕ) (hp : p ∈ R) : sharedSourceCutoff b ≤ p :=
    additional_prime_bound_with_shared_source b hP E hm4 hCore hSmall (hRP p hp) (hROut p hp)
  have hRlow (p : ℕ) (hp : p ∈ R) : 14825182783 ≤ p :=
    (show 14825182783 ≤ sharedSourceCutoff b by cases b <;> decide).trans (hRlarge p hp)
  have hprod (f : ℕ → ℕ) : ∏ p ∈ P, f p = (∏ p ∈ S, f p) * ∏ p ∈ R, f p := by
    have hsplit : S ∪ R = P := Finset.union_sdiff_of_subset hCore
    have hd : Disjoint S R := Finset.disjoint_sdiff
    rw [← hsplit, Finset.prod_union hd]
  let K := 41 ^ e * ∏ p ∈ S, p
  let K' := (1 + 41 ^ e) * ∏ p ∈ S, (p + 1)
  have E_R : (2 ^ m + 1) * K' * ∏ p ∈ R, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ R, p := by
    have hE := E
    rw [hprod (fun p => p + 1), hprod (fun p : ℕ => p)] at hE
    simpa only [K, K', mul_assoc] using hE
  have hFortyOne : Nat.Prime 41 := by norm_num
  have hKold : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hFortyOne).mp (hc.dvd_of_dvd_pow hd))
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ insert 41 S := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hKold c hc h)))
    · obtain ⟨q, hq, hcd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
      exact Finset.mem_insert_of_mem ((Nat.prime_dvd_prime_iff_eq hc (hP q (hCore hq)).1).mp hcd ▸ hq)
  have hKpos : 0 < K := by
    apply Nat.mul_pos (by positivity)
    exact Finset.prod_pos fun p hp => (hP p (hCore hp)).1.pos
  have hβ (p : ℕ) (hp : p ∈ R) : 1 + 1 / (p : ℚ) ≤ ratio p ∧
      ratio p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    ⟨one_add_le_B (hP p (hRP p hp)).1.two_le, le_rfl⟩
  obtain ⟨L, hLR, hLF, hMain⟩ := master_gen (fun p hp => hP p (hRP p hp)) hK hKpos E_R ratio hβ
    (fun p hp c hc hd hl hneq => False.elim (hneq rfl))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hFortyOne (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hKold E
  have hPartition : ∀ q ∈ S, q ∈ unassignedWithSharedSource b ∨ q ∈ assignedOdd b ∨ q = 5 := by
    cases b <;> decide
  have hKnown : knownSuppliers b ⊆ S := by cases b <;> decide
  have hAssigned : ∀ q ∈ assignedOdd b, ∃ v ∈ knownSuppliers b, q ∣ v + 1 := by
    cases b <;> decide
  have hAvail (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
      (hd : q ∣ p + 1) : q ∈ unassignedWithSharedSource b := by
    have hqS := (Finset.mem_insert.mp (hLF p hp q hq hq2 hd)).resolve_left hq41
    rcases hPartition q hqS with ha | hdq | rfl
    · exact ha
    · obtain ⟨v, hv, hvd⟩ := hAssigned q hdq
      have heq := F3 q hq hq2 (Finset.notMem_singleton.mpr hq41) p (hRP p (hLR hp))
        v (hCore (hKnown hv)) hd hvd
      exact (hROut p (hLR hp) (heq.symm ▸ hKnown hv)).elim
    · exact (h5no p (hRP p (hLR hp)) hd).elim
  let hasAvailableFactor := fun p : ℕ => ∃ q ∈ unassignedWithSharedSource b, q ∣ p + 1
  let U := L.filter hasAvailableFactor
  let T := L.filter (fun p => ¬ hasAvailableFactor p)
  have hPure : ∏ p ∈ T, ratio p ≤ 1 + 31 / (10 : ℚ) ^ 13 := by
    have hForm : ∀ p ∈ T, ∃ k j, 1 ≤ k ∧ p + 1 = 2 ^ k * 41 ^ j := by
      intro p hpT
      obtain ⟨hpL, hpNo⟩ := Finset.mem_filter.mp hpT
      obtain ⟨k, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 41)
        (Nat.succ_ne_zero p) (by
          intro q hq hq2 hd
          by_contra! hn
          exact hpNo ⟨q, hAvail p hpL q hq hq2 hn hd, hd⟩)
      refine ⟨k, j, ?_, heq⟩
      by_contra! hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at heq
      have hodd := (hP p (hRP p (hLR hpL))).1.eq_two_or_odd.resolve_left
        (hP p (hRP p (hLR hpL))).2
      have h41odd : (41 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    refine large_pure_leaf_product_bound
      (fun p hp => (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1) ?_ hForm
    intro p hp
    obtain ⟨i, j, hi, heq⟩ := hForm p hp
    have hpE : p = 2 ^ i * 41 ^ j - 1 := by omega
    exact hpE.symm ▸ pure_prime_large hi (hpE ▸ (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1)
      (hpE ▸ hRlow p (hLR (Finset.mem_filter.mp hp).1))
  have hMixed : ∏ p ∈ U, ratio p ≤ supplierProduct b := by
    have hd (p : ℕ) (hp : p ∈ U) : ∃ q ∈ unassignedWithSharedSource b, q ∣ p + 1 :=
      (Finset.mem_filter.mp hp).2
    choose! f hf using hd
    have hFL (p : ℕ) (hp : p ∈ U) : p ∈ R := hLR (Finset.mem_filter.mp hp).1
    have hmin (p : ℕ) (hp : p ∈ U) : supplierMinimum b (f p) ≤ p := by
      unfold supplierMinimum
      split
      · rename_i hq
        exact supplier_minimum_for_shared_source (hP p (hRP p (hFL p hp))).1
          (hP p (hRP p (hFL p hp))).2 (hq ▸ (hf p hp).2)
      split
      · rename_i hb
        subst b
        split
        · rename_i hq
          have hd : 1762131967 ∣ p + 1 := hq ▸ (hf p hp).2
          exact supplier_lower_bound_with_paired_shared_sources 0 hP E hm4 hCore hSmall
            (hRP p (hFL p hp)) hd
        split
        · rename_i hq
          have hd : 2751458011 ∣ p + 1 := hq ▸ (hf p hp).2
          exact supplier_lower_bound_with_paired_shared_sources 1 hP E hm4 hCore hSmall
            (hRP p (hFL p hp)) hd
        split
        · rename_i hq
          have hd : 2096893 ∣ p + 1 := hq ▸ (hf p hp).2
          exact supplier_lower_bound_with_paired_shared_sources 2 hP E hm4 hCore hSmall
            (hRP p (hFL p hp)) hd
        · exact hRlarge p (hFL p hp)
      · exact hRlarge p (hFL p hp)
    have hInj : Set.InjOn f U := by
      intro p hp q hq heq
      have hpU : p ∈ U := hp
      have hqU : q ∈ U := hq
      let qFactor := f p
      have hcMem : qFactor ∈ unassignedWithSharedSource b := (hf p hpU).1
      have hCS : unassignedWithSharedSource b ⊆ S := by cases b <;> decide
      have hcPrime := (hP qFactor (hCore (hCS hcMem))).1
      have hc2 := (hP qFactor (hCore (hCS hcMem))).2
      have hc41 : qFactor ∉ ({41} : Finset ℕ) := by
        have hcU : (41 : ℕ) ∉ unassignedWithSharedSource b := by cases b <;> decide
        intro hh
        exact hcU (Finset.mem_singleton.mp hh ▸ hcMem)
      have hqD : qFactor ∣ q + 1 := by
        dsimp [qFactor]
        rw [heq]
        exact (hf q hqU).2
      exact F3 qFactor hcPrime hc2 hc41 p (hRP p (hFL p hpU)) q (hRP q (hFL q hqU))
        (hf p hpU).2 hqD
    calc
      ∏ p ∈ U, ratio p ≤ ∏ p ∈ U, ratio (supplierMinimum b (f p)) :=
        Finset.prod_le_prod
          (fun p hp => B_nonneg (hP p (hRP p (hFL p hp))).1.one_lt.le)
          (fun p hp => ratio_le_of_le (supplierMinimum_pos b (f p)) (hmin p hp))
      _ = ∏ q ∈ U.image f, ratio (supplierMinimum b q) := (Finset.prod_image (f := fun q => ratio (supplierMinimum b q)) hInj).symm
      _ ≤ supplierProduct b := Finset.prod_le_prod_of_subset_of_one_le
        (by intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (hf p hp).1)
        (fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos b q)))
        (fun q _ _ => ratio_one_le (supplierMinimum_pos b q))
  have hT0 : 0 ≤ ∏ p ∈ T, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1.one_lt.le
  have hSup0 : 0 ≤ supplierProduct b :=
    Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos b q))
  have hProduct : ∏ p ∈ L, ratio p ≤ supplierProduct b * (1 + 31 / (10 : ℚ) ^ 13) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L hasAvailableFactor]
    exact mul_le_mul hMixed hPure hT0 hSup0
  have hRatio :
      ((K' : ℚ) / K) = (((1 + 41 ^ e : ℕ) : ℚ) / ((41 ^ e : ℕ) : ℚ)) *
        ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    simp only [K, K', Nat.cast_mul, Nat.cast_prod]
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p (hCore hp)).1.ne_zero
    push_cast
    field_simp
  have hm61 := exponent_ge_61_with_131071 hP E hOldCore
  have hmpow : (2 : ℚ) ^ 61 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm61
  have hmBound : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 61 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hmpow)
  have heBound := kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he
  have hCore0 : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hCoefficients := mul_le_mul_of_nonneg_right
    (mul_le_mul hmBound heBound (by positivity) (by positivity)) hCore0
  have hProd0 : 0 ≤ ∏ p ∈ L, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR hp))).1.one_lt.le
  have hFinish := mul_le_mul hCoefficients hProduct hProd0 (mul_nonneg (by positivity) hCore0)
  rw [hRatio, ← mul_assoc] at hMain
  exact (not_le_of_gt (numeric_cap b)) (hMain.trans hFinish)

private theorem not_2147483647_with_1762131967 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : sharedSourceCore ⊆ P) (h176 : 1762131967 ∈ P) : 2147483647 ∉ P := by
  intro h214
  apply lower_kill hP (by norm_num : Nat.Prime 41) E
    (Finset.insert_subset h176 (Finset.insert_subset h214 hCore))
  norm_num [sharedSourceCore, coreWith33554167, coreWith131071,
    Finset.prod_insert, Finset.prod_singleton]

private theorem not_7414796863_with_paired_sources {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : sharedSourceCore ⊆ P) (h176 : 1762131967 ∈ P) (h275 : 2751458011 ∈ P) :
    7414796863 ∉ P := by
  intro h741
  apply lower_kill hP (by norm_num : Nat.Prime 41) E
    (Finset.insert_subset h741 (Finset.insert_subset h176 (Finset.insert_subset h275 hCore)))
  norm_num [sharedSourceCore, coreWith33554167, coreWith131071,
    Finset.prod_insert, Finset.prod_singleton]

/-- The first simple supplier candidate of 3361 cannot occur in this core. -/
theorem excludes_1762131967_with_shared_source {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : sharedSourceCore ⊆ P) : 1762131967 ∉ P := by
  intro h176
  have hn214 := not_2147483647_with_1762131967 hP E hCore h176
  by_cases h275 : 2751458011 ∈ P
  · have hn741 := not_7414796863_with_paired_sources hP E hCore h176 h275
    apply impossible_configurations_of_shared_source .with1762131967And2751458011 hP E hm4 he
      (Finset.insert_subset h176 (Finset.insert_subset h275 hCore))
    intro p hp hpP
    simp only [smallPrimesWithSharedSource, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · decide
    · exact (hn214 hpP).elim
    · decide
    · exact (hn741 hpP).elim
  by_cases h741 : 7414796863 ∈ P
  · apply impossible_configurations_of_shared_source .with1762131967And7414796863 hP E hm4 he
      (Finset.insert_subset h176 (Finset.insert_subset h741 hCore))
    intro p hp hpP
    simp only [smallPrimesWithSharedSource, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · decide
    · exact (hn214 hpP).elim
    · exact (h275 hpP).elim
    · decide
  · apply impossible_configurations_of_shared_source .with1762131967 hP E hm4 he
      (Finset.insert_subset h176 hCore)
    intro p hp hpP
    simp only [smallPrimesWithSharedSource, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · decide
    · exact (hn214 hpP).elim
    · exact (h275 hpP).elim
    · exact (h741 hpP).elim

/-- The shared source for 26407 and 33554167 forces 2147483647 or 2751458011. -/
theorem requires_2147483647_or_2751458011_with_shared_source {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : sharedSourceCore ⊆ P) :
    2147483647 ∈ P ∨ 2751458011 ∈ P := by
  by_contra! hn
  have hn176 := excludes_1762131967_with_shared_source hP E hm4 he hCore
  by_cases h741 : 7414796863 ∈ P
  · apply impossible_configurations_of_shared_source .with7414796863 hP E hm4 he
      (Finset.insert_subset h741 hCore)
    intro p hp hpP
    simp only [smallPrimesWithSharedSource, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hn176 hpP).elim
    · exact (hn.1 hpP).elim
    · exact (hn.2 hpP).elim
    · decide
  · apply impossible_configurations_of_shared_source .base hP E hm4 he hCore
    intro p hp hpP
    simp only [smallPrimesWithSharedSource, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hn176 hpP).elim
    · exact (hn.1 hpP).elim
    · exact (hn.2 hpP).elim
    · exact (h741 hpP).elim

/-- When both remaining small primes occur, their joint presence raises the
cutoff for other simple primes to 8604500392. -/
theorem additional_prime_bound_with_both_small_shared_sources {m e x : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : sharedSourceCore ⊆ P) (h214 : 2147483647 ∈ P) (h275 : 2751458011 ∈ P)
    (hx : x ∈ P) (hxOut : x ∉ insert 2147483647 (insert 2751458011 sharedSourceCore)) :
    8604500392 ≤ x := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (8604500391 : ℚ)) *
      ∏ p ∈ insert 2147483647 (insert 2751458011 sharedSourceCore), (1 + 1 / (p : ℚ)) := by
    norm_num [sharedSourceCore, coreWith33554167, coreWith131071,
      Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset h214 (Finset.insert_subset h275 hCore)) hcap x hx hxOut)

/-- The lower cutoff excludes 7414796863 when both remaining small primes occur. -/
theorem excludes_7414796863_with_both_small_shared_sources {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hCore : sharedSourceCore ⊆ P) (h214 : 2147483647 ∈ P) (h275 : 2751458011 ∈ P) :
    7414796863 ∉ P :=
  fun hp => (by decide : ¬ 8604500392 ≤ 7414796863)
    (additional_prime_bound_with_both_small_shared_sources hP E hCore h214 h275 hp (by decide))

end OMA.Erdos1052Z41With26407
