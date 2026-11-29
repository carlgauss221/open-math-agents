import Erdos1052H2Z41CoreWith5502883387And1420485343
import Erdos1052H2Z41LargePureLeafCap

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 kk_le)
open private ratio from Erdos1052H2Z41With26407Cap
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources

private def baseCore : Finset ℕ := coreWith5502883387And1420485343 false false
private def availableOdd : Finset ℕ := unassignedWith5502883387And1420485343 false false
private def assignedOdd : Finset ℕ :=
  {3, 7, 13, 127, 163, 1303, 3301, 8191, 131071, 524287, 1048447, 4194271, 33554167, 26407}
private def knownSuppliers : Finset ℕ :=
  {5, 13, 1303, 3301, 26407, 166783, 1048447, 2096893, 4194271, 16777183,
    33554167, 5502883387, 1420485343}

private theorem small_source1420485343 {i j d : ℕ}
    (hsmall : 2 ^ i * 41 ^ j * d < 16384) (hd : d = 1 ∨ d = 3361)
    (hp : (2 * 1420485343 * (2 ^ i * 41 ^ j * d) - 1).Prime) : False := by
  have hdPos : 0 < d := hd.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  have hbare := (Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hdPos).trans_lt hsmall
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 14) (l := 3) hbare (by decide) (by decide)
  rcases hd with rfl | rfl
  all_goals interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 2840970685) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5681941371) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 79 ∣ 11363882743) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22727765487) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 45455530975) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 90911061951) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 181822123903) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 363644247807) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 727288495615) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1454576991231) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 71 ∣ 2909153982463) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5818307964927) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 11636615929855) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 23273231859711) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 116479798125) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 163 ∣ 232959596251) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 465919192503) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 277 ∣ 931838385007) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1863676770015) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 3727353540031) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7454707080063) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 311 ∣ 14909414160127) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 29818828320255) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 4775671723165) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 9551343446331) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 19102686892663) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 38205373785327) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 9548502475645) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 19097004951291) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 38194009902583) (by decide) (by decide) hp

/-- With the enlarged core and neither optional small source, any simple
source of 1420485343 is at least 46546463719423. -/
theorem supplier_bound_1420485343_in_base_core {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith5502883387And1420485343 false false ⊆ P)
    (hn281 : 28194111487 ∉ P) (hn459 : 45979404571 ∉ P)
    (hp : p ∈ P) (hd : 1420485343 ∣ p + 1) : 46546463719423 ≤ p := by
  by_contra! hsmall
  have hNo : ∀ r ∈ baseCore, ¬ 1420485343 ∣ r + 1 := by decide
  have hOut : p ∉ baseCore := fun h => hNo p h hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htSmall : t < 16384 := by clear * - hsmall ht; omega
  have hCut (r : ℕ) (hr : r ∈ P) (hout : r ∉ baseCore) : 16384 ≤ r :=
    (by decide : 16384 ≤ cutoffWith5502883387And1420485343 false false).trans
      (additional_prime_bound_with_5502883387_and_1420485343 false false hP E hm4 hCore
        (fun _ => hn281) (fun _ => hn459) hr hout)
  have hClass : ∀ r ∈ baseCore, r < 16384 →
      r ∈ ({3361} : Finset ℕ) ∨ r = 5 ∨ ∃ u ∈ baseCore, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hOut ht htpos htSmall
  have hformD : ∏ r ∈ D, r = 1 ∨ ∏ r ∈ D, r = 3361 := by
    have hall : ∀ A ∈ ({3361} : Finset ℕ).powerset, ∏ r ∈ A, r = 1 ∨ ∏ r ∈ A, r = 3361 := by decide
    exact hall D (Finset.mem_powerset.mpr hD)
  have hpEq : p = 2 * 1420485343 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  exact small_source1420485343 (hform ▸ htSmall) hformD (hform ▸ (hpEq ▸ (hP p hp).1))

set_option maxHeartbeats 1000000 in
private theorem pure_prime_large {i j : ℕ} (hi : 1 ≤ i)
    (hp : (2 ^ i * 41 ^ j - 1).Prime)
    (hlo : 176092268383 ≤ 2 ^ i * 41 ^ j - 1) : 1000000000000 ≤ 2 ^ i * 41 ^ j - 1 := by
  by_contra! hsmall
  have hlt : 2 ^ i * 41 ^ j < 1000000000001 := by clear * - hsmall; omega
  obtain ⟨hi', hj'⟩ := cofactor_exponents_below (k := 40) (l := 8) hlt (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hlo <;> norm_num at hsmall
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 274877906943) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 549755813887) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 176093659135) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 352187318271) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 37 ∣ 704374636543) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 225620000767) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 451240001535) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 902480003071) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 289075625983) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 578151251967) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 185189072895) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 337 ∣ 370378145791) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 740756291583) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 237273499647) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 474546999295) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 949093998591) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 304006671423) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 448999 ∣ 608013342847) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 389508547761) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 779017095523) (by decide) (by decide) hp

private def supplierMinimum (q : ℕ) : ℕ :=
  if q = 1420485343 then 46546463719423 else 176092268383

private def supplierProduct : ℚ := ∏ q ∈ availableOdd, ratio (supplierMinimum q)

private theorem supplierMinimum_pos (q : ℕ) : 1 < supplierMinimum q := by
  unfold supplierMinimum
  split <;> decide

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
private theorem numeric_cap :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ baseCore, (1 + 1 / (p : ℚ))) *
      (supplierProduct * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  norm_num [baseCore, coreWith5502883387And1420485343,
    coreWith33554167, coreWith131071, supplierProduct, availableOdd, unassignedWith5502883387And1420485343, supplierMinimum,
    ratio, Finset.prod_insert, Finset.prod_singleton]

set_option maxHeartbeats 3000000 in
/-- The core cannot occur if both 28194111487 and 45979404571 are absent. -/
theorem excludes_base_core_without_small_sources {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : baseCore ⊆ P)
    (hn281 : 28194111487 ∉ P) (hn459 : 45979404571 ∉ P) : False := by
  classical
  let S := baseCore
  let R := P \ S
  have hOldCore : coreWith131071 ⊆ P := by
    have hs : coreWith131071 ⊆ baseCore := by decide
    exact hs.trans hCore
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hROut (p : ℕ) (hp : p ∈ R) : p ∉ S := (Finset.mem_sdiff.mp hp).2
  have hRlarge (p : ℕ) (hp : p ∈ R) : 176092268383 ≤ p :=
    additional_prime_bound_with_5502883387_and_1420485343 false false hP E hm4 hCore
      (fun _ => hn281) (fun _ => hn459) (hRP p hp) (hROut p hp)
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
  have hPartition : ∀ q ∈ S, q ∈ availableOdd ∨ q ∈ assignedOdd ∨ q = 5 := by
    decide
  have hKnown : knownSuppliers ⊆ S := by decide
  have hAssigned : ∀ q ∈ assignedOdd, ∃ v ∈ knownSuppliers, q ∣ v + 1 := by
    decide
  have hAvail (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
      (hd : q ∣ p + 1) : q ∈ availableOdd := by
    have hqS := (Finset.mem_insert.mp (hLF p hp q hq hq2 hd)).resolve_left hq41
    rcases hPartition q hqS with ha | hdq | rfl
    · exact ha
    · obtain ⟨v, hv, hvd⟩ := hAssigned q hdq
      have heq := F3 q hq hq2 (Finset.notMem_singleton.mpr hq41) p (hRP p (hLR hp))
        v (hCore (hKnown hv)) hd hvd
      exact (hROut p (hLR hp) (heq.symm ▸ hKnown hv)).elim
    · exact (h5no p (hRP p (hLR hp)) hd).elim
  let hasAvailableFactor := fun p : ℕ => ∃ q ∈ availableOdd, q ∣ p + 1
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
      (hpE ▸ hRlarge p (hLR (Finset.mem_filter.mp hp).1))
  have hMixed : ∏ p ∈ U, ratio p ≤ supplierProduct := by
    have hd (p : ℕ) (hp : p ∈ U) : ∃ q ∈ availableOdd, q ∣ p + 1 :=
      (Finset.mem_filter.mp hp).2
    choose! f hf using hd
    have hFL (p : ℕ) (hp : p ∈ U) : p ∈ R := hLR (Finset.mem_filter.mp hp).1
    have hmin (p : ℕ) (hp : p ∈ U) : supplierMinimum (f p) ≤ p := by
      unfold supplierMinimum
      split
      · rename_i hq
        exact supplier_bound_1420485343_in_base_core hP E hm4 hCore hn281 hn459
          (hRP p (hFL p hp)) (hq ▸ (hf p hp).2)
      · exact hRlarge p (hFL p hp)
    have hInj : Set.InjOn f U := by
      intro p hp q hq heq
      have hpU : p ∈ U := hp
      have hqU : q ∈ U := hq
      let qFactor := f p
      have hcMem : qFactor ∈ availableOdd := (hf p hpU).1
      have hCS : availableOdd ⊆ S := by decide
      have hcPrime := (hP qFactor (hCore (hCS hcMem))).1
      have hc2 := (hP qFactor (hCore (hCS hcMem))).2
      have hc41 : qFactor ∉ ({41} : Finset ℕ) := by
        have hcU : (41 : ℕ) ∉ availableOdd := by decide
        intro hh
        exact hcU (Finset.mem_singleton.mp hh ▸ hcMem)
      have hqD : qFactor ∣ q + 1 := by
        dsimp [qFactor]
        rw [heq]
        exact (hf q hqU).2
      exact F3 qFactor hcPrime hc2 hc41 p (hRP p (hFL p hpU)) q (hRP q (hFL q hqU))
        (hf p hpU).2 hqD
    calc
      ∏ p ∈ U, ratio p ≤ ∏ p ∈ U, ratio (supplierMinimum (f p)) :=
        Finset.prod_le_prod
          (fun p hp => B_nonneg (hP p (hRP p (hFL p hp))).1.one_lt.le)
          (fun p hp => ratio_le_of_le (supplierMinimum_pos (f p)) (hmin p hp))
      _ = ∏ q ∈ U.image f, ratio (supplierMinimum q) := (Finset.prod_image (f := fun q => ratio (supplierMinimum q)) hInj).symm
      _ ≤ supplierProduct := Finset.prod_le_prod_of_subset_of_one_le
        (by intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (hf p hp).1)
        (fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q)))
        (fun q _ _ => ratio_one_le (supplierMinimum_pos q))
  have hT0 : 0 ≤ ∏ p ∈ T, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1.one_lt.le
  have hSup0 : 0 ≤ supplierProduct :=
    Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q))
  have hProduct : ∏ p ∈ L, ratio p ≤ supplierProduct * (1 + 31 / (10 : ℚ) ^ 13) := by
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
  exact (not_le_of_gt numeric_cap) (hMain.trans hFinish)

/-- At least one of 28194111487 and 45979404571 occurs in the base core. -/
theorem requires_28194111487_or_45979404571 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e)
    (hCore : coreWith5502883387And1420485343 false false ⊆ P) :
    28194111487 ∈ P ∨ 45979404571 ∈ P := by
  by_contra! hn
  exact excludes_base_core_without_small_sources hP E hm4 he hCore hn.1 hn.2

end OMA.Erdos1052Z41With26407
