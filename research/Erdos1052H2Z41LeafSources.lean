import Erdos1052H2Z41With26407Cap

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem even_supplier_multiplier {q p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq2 : ¬ 2 ∣ q) (hd : q ∣ p + 1) : ∃ t, 0 < t ∧ p + 1 = 2 * q * t := by
  obtain ⟨k, hk⟩ := hd
  have ho := hp.eq_two_or_odd.resolve_left hp2
  have h2 : 2 ∣ p + 1 := by omega
  obtain ⟨t, ht⟩ := (Nat.prime_two.dvd_mul.mp (hk ▸ h2)).resolve_left hq2
  have htpos : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
    rw [ht, mul_zero] at hk
    omega
  exact ⟨t, htpos, by rw [hk, ht]; ring⟩

private theorem leaf_supplier_cofactor {m e p q t : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hqlarge : 166784 < q) (ht : p + 1 = 2 * q * t)
    (htpos : 0 < t) (htsmall : t < 6724) (htskip : ¬ 3361 ∣ t) :
    ∃ i j, t = 2 ^ i * 41 ^ j := by
  have hq : q ∣ p + 1 := ⟨2 * t, by rw [ht]; ring⟩
  have impossible {s : ℕ} (hs : s ≤ 166783) (heq : p = s) : False := by
    have hqle := Nat.le_of_dvd (Nat.succ_pos p) hq
    omega
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_with_131071 hP E hCore
  apply two_pow_mul_pow_of_odd_primes_eq htpos.ne'
  intro r hr hr2 hrt
  by_contra hr41
  have hd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
  have hrlt := (Nat.le_of_dvd htpos hrt).trans_lt htsmall
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hd
  have hrCore : r ∈ coreWith131071 := by
    by_contra h
    have := hcut r hrP h
    omega
  have hc : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 163 ∨
      r = 1303 ∨ r = 3301 ∨ r = 3361 := by
    simp only [coreWith131071, Finset.mem_insert, Finset.mem_singleton] at hrCore
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact impossible (by decide) (h3src p hp hd)
  · exact h5no p hp hd
  · exact impossible (by decide : 13 ≤ 166783)
      (F3 7 hr hr2 (by decide) p hp 13 (hCore (by decide)) hd (by decide))
  · exact impossible (by decide : 3301 ≤ 166783)
      (F3 13 hr hr2 (by decide) p hp 3301 (hCore (by decide)) hd (by decide))
  · exact impossible (by decide : 3301 ≤ 166783)
      (F3 127 hr hr2 (by decide) p hp 3301 (hCore (by decide)) hd (by decide))
  · exact impossible (by decide : 1303 ≤ 166783)
      (F3 163 hr hr2 (by decide) p hp 1303 (hCore (by decide)) hd (by decide))
  · exact impossible (by decide : 166783 ≤ 166783)
      (F3 1303 hr hr2 (by decide) p hp 166783 (hCore (by decide)) hd (by decide))
  · exact impossible (by decide : 26407 ≤ 166783)
      (F3 3301 hr hr2 (by decide) p hp 26407 (hCore (by decide)) hd (by decide))
  · exact htskip hrt

private theorem cofactor_exponents_below {i j b k l : ℕ}
    (hsmall : 2 ^ i * 41 ^ j < b) (hi : b ≤ 2 ^ k) (hj : b ≤ 41 ^ l) :
    i < k ∧ j < l := by
  constructor
  · by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hm := Nat.le_mul_of_pos_right (2 ^ i) (show 0 < 41 ^ j by positivity)
    exact (not_le_of_gt hsmall) (hi.trans (hp.trans hm))
  · by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < (41 : ℕ)) h
    have hm := Nat.le_mul_of_pos_left (41 ^ j) (show 0 < 2 ^ i by positivity)
    exact (not_le_of_gt hsmall) (hj.trans (hp.trans hm))

private theorem no_small_leaf_supplier_10747903 {i j : ℕ}
    (hsmall : 2 ^ i * 41 ^ j < 6724)
    (hp : (2 * 10747903 * (2 ^ i * 41 ^ j) - 1).Prime) : False := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 13) (l := 3) hsmall
    (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 21495805) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 42991611) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 85983223) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 171966447) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 343932895) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 687865791) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1811 ∣ 1375731583) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2751463167) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 5502926335) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11005852671) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 173 ∣ 22011705343) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 44023410687) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 88046821375) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 881328045) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1762656091) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3525312183) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 7050624367) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14101248735) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 9661 ∣ 28202497471) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 56404994943) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 112809989887) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 36134449885) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 72268899771) (by decide) (by decide)) hp

private theorem no_small_leaf_supplier_13770751 {i j : ℕ}
    (hsmall : 2 ^ i * 41 ^ j < 82)
    (hp : (2 * 13770751 * (2 ^ i * 41 ^ j) - 1).Prime) : False := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 7) (l := 2) hsmall
    (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 27541501) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 55083003) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 110166007) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 220332015) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1889 ∣ 440664031) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 881328063) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 28669 ∣ 1762656127) (by decide) (by decide)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1129201581) (by decide) (by decide)) hp


/-- A sharper bound for a simple prime supplying 10747903 in the branch containing 131071. -/
theorem leaf_supplier_bound_10747903_with_131071 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 10747903 ∣ p + 1) : 144537799543 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 6724 := by clear * - ht hsmall; omega

  by_cases hskip : 3361 ∣ t
  · obtain ⟨k, hk⟩ := hskip
    have hkpos : 0 < k := by omega
    have hklt : k < 3 := by omega
    have hpEq : p = 72247403966 * k - 1 := by rw [hk] at ht; omega
    have hpPrime : (72247403966 * k - 1).Prime := hpEq ▸ (hP p hp).1
    interval_cases k
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 72247403965) (by decide) (by decide)) hpPrime
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 144494807931) (by decide) (by decide)) hpPrime
  · obtain ⟨i, j, hform⟩ := leaf_supplier_cofactor hP E hm4 hCore hp (by decide) ht
      htpos htlt hskip
    have hpEq : p = 2 * 10747903 * (2 ^ i * 41 ^ j) - 1 := by
      rw [← hform, ← ht, Nat.add_sub_cancel]
    exact no_small_leaf_supplier_10747903 (hform ▸ htlt) (hpEq ▸ (hP p hp).1)

/-- A sharper bound for a simple prime supplying 13770751 in the branch containing 131071. -/
theorem leaf_supplier_bound_13770751_with_131071 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 13770751 ∣ p + 1) : 2258403163 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 82 := by clear * - ht hsmall; omega

  have hskip : ¬ 3361 ∣ t := fun h => (by omega : ¬ 3361 ≤ t) (Nat.le_of_dvd htpos h)
  obtain ⟨i, j, hform⟩ := leaf_supplier_cofactor hP E hm4 hCore hp (by decide) ht
    htpos (htlt.trans (by decide)) hskip
  have hpEq : p = 2 * 13770751 * (2 ^ i * 41 ^ j) - 1 := by
    rw [← hform, ← ht, Nat.add_sub_cancel]
  exact no_small_leaf_supplier_13770751 (hform ▸ htlt) (hpEq ▸ (hP p hp).1)

private theorem leaf_has_no_even_root {q a t : ℕ}
    (hq : q.Prime) (hmod : q % 4 = 3) (hEven : 2 ∣ t) :
    ¬ q ∣ a ^ t + 1 := by
  obtain ⟨k, rfl⟩ := hEven
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (a ^ (2 * k) + 1) q).mpr hd
  push_cast at hz
  have hsq : ((a : ZMod q) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_comm k 2]
    exact eq_neg_of_add_eq_zero_left hz
  let y : ZMod q := (a : ZMod q) ^ k
  have hy : y ^ 2 = -1 := hsq
  have hy0 : y ≠ 0 := by
    intro hy0
    simp [hy0] at hy
  let u := (q - 1) / 2
  have hu : Odd u := Nat.odd_iff.mpr (by
    dsimp [u]
    clear * - hmod
    omega)
  have hqu : q - 1 = 2 * u := by
    dsimp [u]
    clear * - hmod
    omega
  have hF := ZMod.pow_card_sub_one_eq_one hy0
  rw [hqu, pow_mul, hy, hu.neg_pow, one_pow] at hF
  have htwo : (2 : ZMod q) = 0 := by
    have h := congrArg (fun x : ZMod q => x + 1) hF
    simpa only [neg_add_cancel, one_add_one_eq_two] using h.symm
  have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast htwo)
  have hqle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

private theorem leaf_source_from_balance {m e q : ℕ} {P : Finset ℕ} {Q : ℕ → Prop}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hq : q ∈ P) (hq41 : q ≠ 41)
    (h2 : ¬ q ∣ 2 ^ m + 1) (h41 : ¬ q ∣ 1 + 41 ^ e)
    (hQ : ∀ p ∈ P, q ∣ p + 1 → Q p) :
    ∃! p : ℕ, p ∈ P ∧ q ∣ p + 1 ∧ Q p := by
  have hc := (hP q hq).1
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hcd hdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hcd (by norm_num)).mp (hcd.dvd_of_dvd_pow hdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hd : q ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hleft : ¬ q ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    exact fun h => h.elim h2 h41
  obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp
    ((hc.dvd_mul.mp hd).resolve_left hleft)
  have hqK : q ∉ ({41} : Finset ℕ) := by simpa using hq41
  exact ⟨p, ⟨hp, hdiv, hQ p hp hdiv⟩, fun r hr => F3 q hc (hP q hq).2 hqK r hr.1 p hp hr.2.1 hdiv⟩

/-- With both exponents even, 10747903 has a unique simple source satisfying the sharper bound. -/
theorem leaf_source_of_10747903_with_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hCore : coreWith131071 ⊆ P)
    (hq : 10747903 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 10747903 ∣ p + 1 ∧ 144537799543 ≤ p := by
  have hc := (hP 10747903 hq).1
  have hm2 : 2 ∣ m := by omega
  refine leaf_source_from_balance hP E hq (by decide)
    (leaf_has_no_even_root hc (by decide) hm2) ?_ ?_
  · rw [Nat.add_comm]
    exact leaf_has_no_even_root hc (by decide) he2
  · intro p hp hd
    exact leaf_supplier_bound_10747903_with_131071 hP E hm4 hCore hp hd

/-- With both exponents even, 13770751 has a unique simple source satisfying the sharper bound. -/
theorem leaf_source_of_13770751_with_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hCore : coreWith131071 ⊆ P)
    (hq : 13770751 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 13770751 ∣ p + 1 ∧ 2258403163 ≤ p := by
  have hc := (hP 13770751 hq).1
  have hm2 : 2 ∣ m := by omega
  refine leaf_source_from_balance hP E hq (by decide)
    (leaf_has_no_even_root hc (by decide) hm2) ?_ ?_
  · rw [Nat.add_comm]
    exact leaf_has_no_even_root hc (by decide) he2
  · intro p hp hd
    exact leaf_supplier_bound_13770751_with_131071 hP E hm4 hCore hp hd

/-- The common rational factor when both candidate leaves are omitted from the bound. -/
def capWithNeitherCandidateLeaf : ℚ :=
  (1 + 1 / (2 : ℚ) ^ 61) * (1 + 1 / (41 : ℚ) ^ 32) *
  (536870912 / 536870911) * (85983232 / 85983230) * (55083008 / 55083006) * (70575104 /
  70575102) * (180848704 / 180848702) * (115856201 / 115856198) * (8 / 5) * (8 / 7) * (14 / 13)
  * (128 / 127) * (164 / 163) * (1304 / 1303) * (3302 / 3301) * (3362 / 3361) * (8192 / 8191) *
  (26408 / 26407) * (166784 / 166783) * (131072 / 131071) * (524288 / 524287) * (4194272 /
  4194271) * (1048574 / 1048573) * (13520384 / 13520383) * (33554168 / 33554166) * (46137212 /
  46137210) * (27538142 / 27538140) * (108163064 / 108163062) * (141108224 / 141108222) *
  (1121115326 / 1121115324) * (90424352 / 90424350)

/-- The two rational certificates obtained by adding just one candidate with its refined source. -/
theorem cap_with_single_candidate_leaf :
    capWithNeitherCandidateLeaf * (10747904 / 10747903) *
      (144537799544 / 144537799542) < 2 ∧
    capWithNeitherCandidateLeaf * (13770752 / 13770751) *
      (2258403164 / 2258403162) < 2 := by
  norm_num [capWithNeitherCandidateLeaf]

end OMA.Erdos1052Z41With26407
