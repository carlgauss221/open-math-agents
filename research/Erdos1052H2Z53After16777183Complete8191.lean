import Erdos1052H2Z53Complete524287RequiredSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private core_subset from Erdos1052H2Z53Without6781
open private twice_prime_le_of_dvd from Erdos1052H2Z53Complete8191Suppliers

/-- The forced simple primes in the complete 8191 and 524287 core without 1048573. -/
def coreWith16777183Complete8191 : Finset ℕ :=
  insert 16777183 (insert 1724413 (insert 862207 (insert 430783
    (insert 524287 (insert 13567 (insert 16381 core8191))))))

theorem coreWith16777183Complete8191_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P) (h524287 : 524287 ∈ P)
    (hn1048573 : 1048573 ∉ P) :
    coreWith16777183Complete8191 ⊆ P := by
  obtain ⟨h430783, h862207⟩ := mem_430783_and_862207_of_524287_without_1048573
    hP hzP E hm4 hm (by omega) h3 h127 h421 h3391 h8191 h13567 h16381 h524287 hn1048573
  have h1724413 := mem_1724413_of_complete_524287_without_1048573
    hP hzP E hm4 hm (by omega) h3 h127 h421 h3391 h8191 h13567 h16381 h524287 hn1048573
  have h16777183 := mem_16777183_of_complete_524287_without_1048573
    hP hzP E hm4 hm (by omega) h3 h127 h421 h3391 h8191 h13567 h16381 h524287 hn1048573 he
  exact Finset.insert_subset h16777183 (Finset.insert_subset h1724413
    (Finset.insert_subset h862207 (Finset.insert_subset h430783
      (Finset.insert_subset h524287 (Finset.insert_subset h13567 (Finset.insert_subset h16381
        (core_subset hP hzP E hm4 hm (by omega) h127 h421 h3391 h8191)))))))

private theorem raw_core_cutoff {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hC : coreWith16777183Complete8191 ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith16777183Complete8191 → 373562 ≤ p := by
  intro p hp hn
  exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 373561) hP (by norm_num) E hC
    (by norm_num [coreWith16777183Complete8191, core8191, Finset.prod_insert]) p hp hn)

private def cofactorPrimesAfter16777183 : Finset ℕ := {2, 53, 3391, 13567, 16381, 430783}

private theorem assigned_small_sources :
    ∀ r ∈ coreWith16777183Complete8191, r < 1438207 → r ≠ 5 → r ≠ 13 →
      r ∉ cofactorPrimesAfter16777183 →
      ∃ s ∈ coreWith16777183Complete8191, r ∣ s + 1 := by
  decide +kernel

private def cofactor (i j a b c d : ℕ) : ℕ :=
  2 ^ i * 53 ^ j * 3391 ^ a * 13567 ^ b * 16381 ^ c * 430783 ^ d

set_option maxHeartbeats 1000000 in
private theorem cofactor_form_after_16777183 {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (h3 : 3 ∣ m / 2)
    (hC : coreWith16777183Complete8191 ⊆ P)
    (hp : p ∈ P) (hpC : p ∉ coreWith16777183Complete8191)
    (hq : q % 2 = 1) (hk : p + 1 = q * k) (hlim : k < 2876414)
    (hsmall : ∀ r ∈ P, 2 * r ≤ k → r ∈ coreWith16777183Complete8191) :
    ∃ i j a b c d, 0 < i ∧ i < 22 ∧ j < 4 ∧ a < 2 ∧ b < 2 ∧ c < 2 ∧ d < 2 ∧
      k = cofactor i j a b c d := by
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro he
    simp [he] at hk
  have hk0 := Nat.ne_of_gt hkpos
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by omega)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) := fun r hr hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hsub : k.primeFactors ⊆ cofactorPrimesAfter16777183 := by
    intro r hr
    by_contra hn
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun he => hn (by simp [cofactorPrimesAfter16777183, he])
    have hr53 : r ≠ 53 := fun he => hn (by simp [cofactorPrimesAfter16777183, he])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left q
    have hr5 : r ≠ 5 := fun he => h5no p hp (he ▸ hrd)
    have hr13 : r ≠ 13 := fun he =>
      three_not_dvd_half_of_supplier_13 hP E hm4 hp (he ▸ hrd) h3
    have hrSmall := twice_prime_le_of_dvd hrPr hr2 hkpos hkEven hrk
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    obtain ⟨s, hs, hsr⟩ := assigned_small_sources r (hsmall r hrP hrSmall)
      (by omega) hr5 hr13 hn
    have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hC hs) hrd hsr
    exact hpC (heq.symm ▸ hs)
  have hfacOne {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) :
      k.factorization r < 2 := by
    by_contra! hb
    have hpow := (hr.pow_dvd_iff_le_factorization hk0).mpr hb
    exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp
      (hk.symm ▸ (show r * r ∣ k from by simpa only [pow_two] using hpow).mul_left q)
  have hi0 := (Nat.prime_two.dvd_iff_one_le_factorization hk0).mp hkEven
  have exponent_lt {r b : ℕ} (hr : r.Prime) (hb : 2876414 ≤ r ^ b) :
      k.factorization r < b := by
    by_contra! hn
    exact (Nat.not_le.mpr hlim) (hb.trans
      (Nat.le_of_dvd hkpos ((hr.pow_dvd_iff_le_factorization hk0).mpr hn)))
  refine ⟨k.factorization 2, k.factorization 53, k.factorization 3391, k.factorization 13567,
    k.factorization 16381, k.factorization 430783, hi0, exponent_lt Nat.prime_two (by decide),
    exponent_lt hz (by decide), hfacOne (by norm_num) (by decide) (by decide),
    hfacOne (by norm_num) (by decide) (by decide), hfacOne (by norm_num) (by decide) (by decide),
    hfacOne (by norm_num) (by decide) (by decide), ?_⟩
  calc
    k = ∏ r ∈ k.primeFactors, r ^ k.factorization r :=
      Nat.prod_primeFactors_pow_factorization hk0
    _ = ∏ r ∈ cofactorPrimesAfter16777183, r ^ k.factorization r := by
      apply Finset.prod_subset hsub
      intro r _ hr
      have hzero : k.factorization r = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hr
      simp [hzero]
    _ = _ := by
      norm_num [cofactor, cofactorPrimesAfter16777183, Finset.prod_insert, Finset.prod_singleton, mul_assoc]

private def CofactorTable (q bound low : ℕ) (exceptions : Finset ℕ)
    (certificates : List (ℕ × ℕ)) : Prop :=
  ∀ j : Fin 4, ∀ a b c d : Fin 2, ∀ i : Fin 22, 0 < (i : ℕ) →
    let k := cofactor i j a b c d
    let p := q * k - 1
    k < bound → low ≤ p →
      p ∈ exceptions ∨
      let f := ((certificates.find? fun t => t.1 == k).getD (0, 1)).2
      1 < f ∧ f < p ∧ f ∣ p

private def cofactorExceptions1 : Finset ℕ := {524287}

private def cofactorCertificates1 : List (ℕ × ℕ) := [
  (434048, 37), (434144, 191), (434176, 3), (524192, 19), (595508, 11),
  (718892, 383), (719104, 3), (861566, 5), (868096, 3), (868288, 3),
  (868352, 11), (1048384, 3), (1048576, 3), (1191016, 3), (1437784, 3),
  (1438102, 3)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem checked_cofactor_1 :
    CofactorTable 1 1438208 373562 cofactorExceptions1 cofactorCertificates1 := by
  unfold CofactorTable
  intro j a b c d
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

private def cofactorExceptions13567 : Finset ℕ := {46019263, 5890031647, 23554916863, 39021459667}

private def cofactorCertificates13567 : List (ℕ × ℕ) := [
  (2, 43), (4, 3), (8, 5), (16, 3), (32, 191),
  (64, 3), (106, 3), (128, 5), (212, 11), (256, 3),
  (424, 3), (512, 7), (848, 5), (1024, 3), (1696, 3),
  (2048, 5), (4096, 3), (5618, 5), (6782, 83), (6784, 3),
  (8192, 331), (11236, 3), (13564, 3), (13568, 5), (16384, 3),
  (22472, 11527), (27128, 5), (27134, 71), (27136, 3), (32762, 109),
  (32768, 5), (44944, 3), (54256, 3), (54268, 3), (54272, 7),
  (65524, 3), (65536, 3), (89888, 5), (108512, 17), (108536, 7),
  (108544, 3), (131048, 5), (131072, 463), (179776, 3), (217024, 3),
  (217072, 3), (217088, 5), (262096, 3), (262144, 3), (297754, 3),
  (359446, 3), (359552, 31), (434048, 5), (434176, 3), (524192, 19),
  (524288, 5), (595508, 5), (718892, 13), (719104, 3), (861566, 31),
  (868096, 3), (868288, 3), (868352, 769), (1048384, 3), (1048576, 3),
  (1191016, 3), (1437784, 3), (1438102, 3), (1438208, 5), (1723132, 3),
  (1736386, 3), (1736576, 97), (1736704, 3), (2096768, 5), (2097152, 7),
  (2382032, 359), (2875568, 5)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem checked_cofactor_13567 :
    CofactorTable 13567 2876414 0 cofactorExceptions13567 cofactorCertificates13567 := by
  unfold CofactorTable
  intro j a b c d
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

private def cofactorExceptions430783 : Finset ℕ := {38722222303, 46755463687, 56453250583, 186980499583}

private def cofactorCertificates430783 : List (ℕ × ℕ) := [
  (2, 5), (4, 3), (8, 211), (16, 3), (32, 5),
  (64, 3), (106, 3), (128, 19), (212, 5), (256, 3),
  (424, 3), (512, 5), (848, 11), (1024, 3), (1696, 3),
  (2048, 13), (3392, 5), (4096, 3), (5618, 197), (6782, 5),
  (6784, 3), (8192, 5), (11236, 3), (13564, 3), (13568, 79),
  (16384, 3), (22472, 5), (27128, 103), (27134, 31), (27136, 3),
  (32762, 5), (32768, 37), (44944, 3), (54256, 3), (54268, 3),
  (54272, 5), (65524, 3), (65536, 3), (108512, 5), (108544, 3),
  (131072, 5), (179776, 3), (217024, 3), (217072, 3), (217088, 43),
  (262096, 3), (262144, 3), (297754, 3), (359446, 3), (359552, 5),
  (434144, 37), (434176, 3), (524192, 5), (524288, 569), (595508, 11),
  (718892, 5), (719104, 3), (861566, 17), (868096, 3), (868288, 3),
  (868352, 5), (1048384, 3), (1048576, 3), (1191016, 3), (1437784, 3),
  (1438102, 3), (1438208, 41), (1723132, 3), (1736192, 5), (1736386, 3),
  (1736576, 19), (1736704, 3), (2096768, 223), (2097152, 5), (2382032, 5),
  (2875568, 13), (2876204, 11)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem checked_cofactor_430783 :
    CofactorTable 430783 2876414 0 cofactorExceptions430783 cofactorCertificates430783 := by
  unfold CofactorTable
  intro j a b c d
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

private def cofactorExceptions16777183 : Finset ℕ := {14227051183, 227632818943, 9990946693963}

private def cofactorCertificates16777183 : List (ℕ × ℕ) := [
  (2, 5), (4, 3), (8, 19), (16, 3), (32, 5),
  (64, 3), (106, 3), (128, 17), (212, 5), (256, 3),
  (424, 3), (512, 5), (1024, 3), (1696, 3), (2048, 33773),
  (3392, 5), (4096, 3), (5618, 13), (6782, 5), (6784, 3),
  (8192, 5), (11236, 3), (13564, 3), (16384, 3), (22472, 5),
  (27128, 53), (27134, 2879), (27136, 3), (32762, 5), (32768, 17),
  (44944, 3), (54256, 3), (54268, 3), (54272, 5), (65524, 3),
  (65536, 3), (89888, 17), (108512, 5), (108536, 19), (108544, 3),
  (131048, 41), (131072, 5), (179776, 3), (217024, 3), (217072, 3),
  (217088, 691), (262096, 3), (262144, 3), (297754, 3), (359446, 3),
  (359552, 5), (434048, 47), (434144, 23), (434176, 3), (524192, 5),
  (524288, 47), (718892, 5), (719104, 3), (861566, 89), (868096, 3),
  (868288, 3), (868352, 5), (1048384, 3), (1048576, 3), (1191016, 3),
  (1437784, 3), (1438102, 3), (1438208, 307), (1723132, 3), (1736192, 5),
  (1736386, 3), (1736576, 17), (1736704, 3), (2096768, 23), (2097152, 5),
  (2382032, 5), (2875568, 641), (2876204, 110821)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem checked_cofactor_16777183 :
    CofactorTable 16777183 2876414 0 cofactorExceptions16777183 cofactorCertificates16777183 := by
  unfold CofactorTable
  intro j a b c d
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

private def cofactorExceptions1724413 : Finset ℕ := {1462302223, 748478013823}

private def cofactorCertificates1724413 : List (ℕ × ℕ) := [
  (2, 5), (4, 3), (8, 43), (16, 3), (32, 5),
  (64, 3), (106, 3), (128, 8317), (212, 5), (256, 3),
  (424, 3), (512, 5), (1024, 3), (1696, 3), (2048, 13),
  (3392, 5), (4096, 3), (5618, 181), (6782, 5), (6784, 3),
  (8192, 5), (11236, 3), (13564, 3), (13568, 11), (16384, 3),
  (22472, 5), (27128, 7), (27134, 31), (27136, 3), (32762, 5),
  (32768, 181), (44944, 3), (54256, 3), (54268, 3), (54272, 5),
  (65524, 3), (65536, 3), (89888, 71), (108512, 5), (108536, 341281),
  (108544, 3), (131048, 11), (131072, 5), (179776, 3), (217024, 3),
  (217072, 3), (217088, 41), (262096, 3), (262144, 3), (297754, 3),
  (359446, 3), (359552, 5), (434144, 277), (434176, 3), (524192, 5),
  (524288, 1481), (595508, 607), (718892, 5), (719104, 3), (861566, 1801),
  (868096, 3), (868288, 3), (868352, 5), (1048384, 3), (1048576, 3),
  (1191016, 3), (1437784, 3), (1438102, 3), (1438208, 97), (1723132, 3),
  (1736192, 5), (1736386, 3), (1736576, 83), (1736704, 3), (2096768, 1831),
  (2097152, 5), (2382032, 5), (2875568, 7), (2876204, 469787)
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem checked_cofactor_1724413 :
    CofactorTable 1724413 2876414 0 cofactorExceptions1724413 cofactorCertificates1724413 := by
  unfold CofactorTable
  intro j a b c d
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

/-- In the expanded complete 8191 core, every new simple prime is at least 1438207. -/
theorem additional_prime_ge_1438207_after_16777183_complete_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3 : 3 ∣ m / 2)
    (hC : coreWith16777183Complete8191 ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith16777183Complete8191 → 1438207 ≤ p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpC
    by_contra! hsmall
    have hlow := raw_core_cutoff hP E hC p hp hpC
    have hcore_of_small (r : ℕ) (hr : r ∈ P) (hrk : 2 * r ≤ p + 1) :
        r ∈ coreWith16777183Complete8191 := by
      by_contra hn
      have hrlt : r < p := by omega
      exact (not_le_of_gt hsmall) ((ih r hrlt hr hn).trans (by omega))
    obtain ⟨i, j, a, b, c, d, hi0, hi, hj, ha, hb, hc, hd, heq⟩ :=
      cofactor_form_after_16777183 hP E hm4 h3 hC hp hpC (q := 1) (by decide)
        (by simp) (by omega : p + 1 < 2876414) hcore_of_small
    have hEq : p = 1 * cofactor i j a b c d - 1 := by omega
    have hprime := (hP p hp).1
    rw [hEq] at hprime
    have hcheck := checked_cofactor_1 ⟨j,hj⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ ⟨i,hi⟩ hi0
      (by omega : cofactor i j a b c d < 1438208) (hEq ▸ hlow)
    rcases hcheck with hin | hfactor
    · rw [← hEq] at hin
      have hpEq : p = 524287 := Finset.mem_singleton.mp hin
      exact hpC (hpEq.symm ▸ (by decide : 524287 ∈ coreWith16777183Complete8191))
    · exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 hprime

private def additionalSourceTargets : Finset ℕ := {13567, 430783, 16777183, 1724413}

private theorem target_is_odd : ∀ q ∈ additionalSourceTargets, q % 2 = 1 := by
  decide +kernel

private theorem no_internal_simple_source :
    ∀ q ∈ additionalSourceTargets, ∀ p ∈ coreWith16777183Complete8191, ¬ q ∣ p + 1 := by
  decide +kernel

private theorem additional_source_cases_of_table {m e p q : ℕ} {P : Finset ℕ}
    {options : Finset ℕ} {certificates : List (ℕ × ℕ)}
    (hTable : CofactorTable q 2876414 0 options certificates)
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (h3 : 3 ∣ m / 2)
    (hC : coreWith16777183Complete8191 ⊆ P)
    (hq : q ∈ additionalSourceTargets) (hp : p ∈ P) (hd : q ∣ p + 1) :
    p ∈ options ∨ q * 2876414 - 1 ≤ p := by
  by_cases hfar : q * 2876414 - 1 ≤ p
  · exact Or.inr hfar
  left
  have hpC : p ∉ coreWith16777183Complete8191 := fun h => no_internal_simple_source q hq p h hd
  obtain ⟨k, hk⟩ := hd
  have hklim : k < 2876414 := by
    by_contra! hlarge
    have hle := Nat.mul_le_mul_left q hlarge
    omega
  have hcore_of_small (r : ℕ) (hr : r ∈ P) (hrk : 2 * r ≤ k) :
      r ∈ coreWith16777183Complete8191 := by
    by_contra hn
    have h := additional_prime_ge_1438207_after_16777183_complete_8191 hP E hm4 h3 hC r hr hn
    omega
  obtain ⟨i, j, a, b, c, d, hi0, hi, hj, ha, hb, hc, hd, heq⟩ :=
    cofactor_form_after_16777183 hP E hm4 h3 hC hp hpC (target_is_odd q hq) hk hklim hcore_of_small
  have hEq : p = q * cofactor i j a b c d - 1 := by rw [← heq, ← hk, Nat.add_sub_cancel]
  have hcheck := hTable ⟨j,hj⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ ⟨i,hi⟩ hi0
    (heq ▸ hklim) (Nat.zero_le _)
  rcases hcheck with hin | hfactor
  · exact hEq.symm ▸ hin
  · exact (Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hEq ▸ (hP p hp).1)).elim

/-- The simple source of 13567 is 46019263, 23554916863 or at least 39024308737. -/
theorem supplier_13567_cases_after_16777183_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (h3 : 3 ∣ m / 2)
    (hC : coreWith16777183Complete8191 ⊆ P)
    (hp : p ∈ P) (hd : 13567 ∣ p + 1) :
    p = 46019263 ∨ p = 23554916863 ∨ 39024308737 ≤ p := by
  have hs := additional_source_cases_of_table checked_cofactor_13567 hP E hm4 h3 hC
    (by decide) hp hd
  rcases hs with hs | hs
  · simp only [cofactorExceptions13567, Finset.mem_insert, Finset.mem_singleton] at hs
    have hz : Nat.Prime 53 := by norm_num
    have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) := fun r hr hd =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
    obtain ⟨_, _, _, _, _, hNoSquare, _, _⟩ := facts hP hK E
    have hnSq := hNoSquare 13567 (by norm_num) (by decide) (by decide) p hp
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hnSq (by decide)).elim
    · exact Or.inr (Or.inl rfl)
    · exact (hnSq (by decide)).elim
  · exact Or.inr (Or.inr hs)

/-- The source of 430783 is at least 38722222303 after enlarging the core. -/
theorem supplier_430783_ge_38722222303_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (h3 : 3 ∣ m / 2)
    (hC : coreWith16777183Complete8191 ⊆ P)
    (hp : p ∈ P) (hd : 430783 ∣ p + 1) :
    38722222303 ≤ p := by
  rcases additional_source_cases_of_table checked_cofactor_430783 hP E hm4 h3 hC
    (by decide) hp hd with h | h
  · exact (show ∀ x ∈ cofactorExceptions430783, 38722222303 ≤ x by decide) p h
  · exact (by decide : 38722222303 ≤ 430783 * 2876414 - 1).trans h

/-- The three small simple sources of 16777183 after enlarging the core. -/
theorem supplier_16777183_cases_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (h3 : 3 ∣ m / 2)
    (hC : coreWith16777183Complete8191 ⊆ P)
    (hp : p ∈ P) (hd : 16777183 ∣ p + 1) :
    p = 14227051183 ∨ p = 227632818943 ∨ p = 9990946693963 ∨ 48258124061761 ≤ p := by
  simpa only [cofactorExceptions16777183, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    using additional_source_cases_of_table checked_cofactor_16777183 hP E hm4 h3 hC
      (by decide) hp hd

/-- There are only two possible simple sources of 1724413 below 4960125694981. -/
theorem supplier_1724413_cases_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (h3 : 3 ∣ m / 2)
    (hC : coreWith16777183Complete8191 ⊆ P)
    (hp : p ∈ P) (hd : 1724413 ∣ p + 1) :
    p = 1462302223 ∨ p = 748478013823 ∨ 4960125694981 ≤ p := by
  simpa only [cofactorExceptions1724413, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    using additional_source_cases_of_table checked_cofactor_1724413 hP E hm4 h3 hC
      (by decide) hp hd

end OMA.Erdos1052Z53With421.Branch8191
