import Erdos1052H2Z53Complete8191Next152Cases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

open private twice_prime_le_of_dvd from Erdos1052H2Z53Complete8191Suppliers
open private remainingFactors assigned_source_of_small_core_prime
  from Erdos1052H2Z53Complete8191ExtraPrimes

/-- The complete 8191 chain expanded by 152450047 and the pair 1462302223, 2944909171. -/
def coreAfter1462302223And2944909171 : Finset ℕ :=
  insert 1462302223 (insert 2944909171 coreAfter152450047)

private theorem all_pair_core_primes_present {P : Finset ℕ}
    (hCore : coreAfter1462302223And2944909171 ⊆ P) : complete8191SourceChainCore ⊆ P := by
  intro p hp
  apply hCore
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))

private theorem pair_core_abundancy :
    (2 : ℚ) ≤ (1 + 1 / 130634419) *
      ∏ p ∈ complete8191SourceChainCore, (1 + 1 / (p : ℚ)) := by
  decide +kernel

/-- A short cofactor has at most one available odd chain prime besides 53. -/
private theorem source_cofactor_after_1462_pair {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3div : 3 ∣ m / 2)
    (hCore : complete8191SourceChainCore ⊆ P)
    (hcut : ∀ r ∈ P, r ∉ complete8191SourceChainCore → 130634420 ≤ r)
    (hp : p ∈ P) (hpC : p ∉ complete8191SourceChainCore)
    (hq : q ∈ P) (hq53 : q ≠ 53)
    (hk : p + 1 = q * k) (hlim : k < 33554432) :
    ¬ q ∣ k ∧ ∃ i j r, 0 < i ∧ i < 25 ∧ j < 5 ∧ r ∈ remainingFactors ∧
      k = 2 ^ i * 53 ^ j * r := by
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) := fun r hr hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h5no := (setup5 hP hz (by decide) E hm4).2.2.1
  have hkPos : 0 < k := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hk
  have hpEven : 2 ∣ p + 1 := by
    have hOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    omega
  have hEven := (Nat.prime_two.dvd_mul.mp (hk ▸ hpEven)).resolve_left
    (fun h => (hP q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP q hq).1).mp h).symm)
  have hnq : ¬ q ∣ k := fun hd => F6 q (hP q hq).1 (hP q hq).2
    (Finset.notMem_singleton.mpr hq53) p hp (hk.symm ▸ Nat.mul_dvd_mul_left q hd)
  have hR {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) (hd : r ∣ k) :
      r ∈ remainingFactors := by
    have hdp : r ∣ p + 1 := hk.symm ▸ hd.mul_left q
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hdp
    have h2r := twice_prime_le_of_dvd hr hr2 hkPos hEven hd
    have hrC : r ∈ complete8191SourceChainCore := by
      by_contra hrC
      have h := hcut r hrP hrC
      omega
    have hrR : r ∈ remainingFactors := by
      by_contra hno
      have hr5 : r ≠ 5 := fun h => h5no p hp (h ▸ hdp)
      have hr13 : r ≠ 13 := fun h =>
        three_not_dvd_half_of_supplier_13 hP E hm4 hp (h ▸ hdp) h3div
      obtain ⟨s, hs, hsd⟩ := assigned_source_of_small_core_prime r hrC hno hr5 hr13
      exact hpC ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hCore hs) hdp hsd).symm ▸ hs)
    exact hrR
  have hf : ∃ i j r, r ∈ remainingFactors ∧ k = 2 ^ i * 53 ^ j * r := by
    by_cases hs : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ k
    · obtain ⟨r, hr, hr2, hr53, hd⟩ := hs
      obtain ⟨u, hu⟩ := hd
      have huPos : 0 < u := by
        by_contra! hzero
        simp [Nat.eq_zero_of_le_zero hzero] at hu
        omega
      have huEven := (Nat.prime_two.dvd_mul.mp (hu ▸ hEven)).resolve_left
        (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)
      have hrR := hR hr hr2 hr53 (show r ∣ k from ⟨u, hu⟩)
      have huFactors : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ u → s = 53 := by
        intro s hs hs2 hsu
        by_contra hs53
        have hsR := hR hs hs2 hs53 (hu.symm ▸ hsu.mul_left r)
        have h2s := twice_prime_le_of_dvd hs hs2 huPos huEven hsu
        have hLo : ∀ a ∈ remainingFactors, a ≠ 1 → 13567 ≤ a := by decide
        have hrlo := hLo r hrR hr.ne_one
        have hslo := hLo s hsR hs.ne_one
        have h2rs := Nat.mul_le_mul hrlo ((Nat.mul_le_mul_left 2 hslo).trans h2s)
        omega
      obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt huPos) huFactors
      exact ⟨i, j, r, hrR, by rw [hu, hform, Nat.mul_comm r]⟩
    · obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkPos)
        (fun r hr hr2 hd => Classical.byContradiction fun hn => hs ⟨r,hr,hr2,hn,hd⟩)
      exact ⟨i,j,1, by decide, by simpa only [Nat.mul_one] using hform⟩
  obtain ⟨i,j,r,hr,hform⟩ := hf
  have hrOdd : ¬ 2 ∣ r := (show ∀ a ∈ remainingFactors, ¬ 2 ∣ a by decide) r hr
  have hrPos : 0 < r := (show ∀ a ∈ remainingFactors, 0 < a by decide) r hr
  have hi0 : 0 < i := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero, one_mul] at hform
    rcases Nat.prime_two.dvd_mul.mp (hform ▸ hEven) with hd | hd
    · exact (by decide : ¬ 2 ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hd)
    · exact hrOdd hd
  have hi : i < 25 := by
    by_contra! hn
    have hab := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have hb := Nat.le_mul_of_pos_right (2 ^ i) (show 0 < 53 ^ j * r from
      Nat.mul_pos (by positivity) hrPos)
    rw [← Nat.mul_assoc, ← hform] at hb
    omega
  have hj : j < 5 := by
    by_contra! hn
    have hab := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hn
    have hb := Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i)
    have hc := Nat.le_mul_of_pos_right (2 ^ i * 53 ^ j) hrPos
    rw [← hform] at hc
    omega
  exact ⟨hnq, i, j, r, hi0, hi, hj, hr, hform⟩

/-- Targets of the longer cofactor sieve for the pair 1462302223, 2944909171. -/
def pair1462SourceTargets : Finset ℕ :=
  {13567, 430783, 1048573, 1438207, 1736191}
/-- The cofactor threshold used for each target prime. -/
def pair1462SourceThreshold (q : ℕ) : ℕ :=
  if q = 13567 then 22112479 else
  if q = 430783 then 2321355 else
  if q = 1048573 then 190736 else
  if q = 1438207 then 695311 else
  575974
/-- The exceptional small source primes found by the sieve. -/
def pair1462SourceExceptions (q : ℕ) : Finset ℕ :=
  if q = 13567 then {46019263, 28451979781, 46755463687} else
  if q = 430783 then {38722222303, 46755463687} else
  if q = 1048573 then {2147477503, 28451979781} else
  if q = 1438207 then {304899883} else
  if q = 1736191 then {222232447, 23556639487} else
  ∅

private def pairSourceCertificates (q : ℕ) : List (ℕ × ℕ) :=
  if q = 13567 then [
    (2, 43), (4, 3), (8, 5), (16, 3),
    (32, 191), (64, 3), (106, 3), (128, 5),
    (212, 11), (256, 3), (424, 3), (512, 7),
    (848, 5), (1024, 3), (1696, 3), (2048, 5),
    (4096, 3), (5618, 5), (6784, 3), (8192, 331),
    (11236, 3), (13568, 5), (16384, 3), (22472, 11527),
    (27136, 3), (32768, 5), (44944, 3), (54272, 7),
    (65536, 3), (89888, 5), (108544, 3), (131072, 463),
    (179776, 3), (217088, 5), (262144, 3), (297754, 3),
    (359552, 31), (434176, 3), (524288, 5), (595508, 5),
    (719104, 3), (861566, 31), (868352, 769), (1048576, 3),
    (1191016, 3), (1438208, 5), (1723132, 3), (1736704, 3),
    (2097152, 7), (2382032, 359), (2876414, 277), (2876416, 3),
    (3448826, 31), (3472382, 41), (3473408, 5), (4194292, 3),
    (4194304, 3), (4764064, 3), (5752828, 3), (5752832, 7),
    (6892528, 3), (6897652, 3), (6944764, 3), (6946816, 3),
    (8388584, 7), (8388608, 5), (9528128, 5), (11505656, 7),
    (11505664, 3), (13785056, 37), (13795304, 341281), (13889528, 5),
    (13893632, 73), (15780962, 7), (16777168, 3), (16777216, 3),
    (19056256, 3)
  ] else
  if q = 430783 then [
    (2, 5), (4, 3), (8, 211), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 19),
    (212, 5), (256, 3), (424, 3), (512, 5),
    (848, 11), (1024, 3), (1696, 3), (2048, 13),
    (3392, 5), (4096, 3), (5618, 197), (6784, 3),
    (8192, 5), (11236, 3), (13568, 79), (16384, 3),
    (22472, 5), (27134, 31), (27136, 3), (32768, 37),
    (44944, 3), (54268, 3), (54272, 5), (65536, 3),
    (108544, 3), (131072, 5), (179776, 3), (217072, 3),
    (217088, 43), (262144, 3), (297754, 3), (359552, 5),
    (434144, 37), (434176, 3), (524288, 569), (595508, 11),
    (719104, 3), (868288, 3), (868352, 5), (1048576, 3),
    (1191016, 3), (1438102, 3), (1438208, 41), (1736576, 19),
    (1736704, 3), (2097146, 37), (2097152, 5)
  ] else
  if q = 1048573 then [
    (2, 5), (4, 3), (8, 7), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 13),
    (212, 5), (256, 3), (424, 3), (512, 5),
    (848, 7), (1024, 3), (1696, 3), (3392, 5),
    (4096, 3), (5618, 33647), (6784, 3), (8192, 5),
    (11236, 3), (13568, 11), (16384, 3), (22472, 5),
    (27136, 3), (32768, 7), (44944, 3), (54268, 3),
    (54272, 5), (65536, 3), (89888, 7), (108536, 7),
    (108544, 3), (131072, 5), (179776, 3)
  ] else
  if q = 1438207 then [
    (2, 709), (4, 3), (8, 5), (16, 3),
    (32, 29), (64, 3), (106, 3), (128, 5),
    (256, 3), (424, 3), (512, 7), (848, 5),
    (1024, 3), (1696, 3), (2048, 5), (3392, 19),
    (4096, 3), (5618, 5), (6784, 3), (8192, 2137),
    (11236, 3), (13568, 5), (16384, 3), (22472, 18049),
    (27134, 277), (27136, 3), (32768, 5), (44944, 3),
    (54268, 3), (54272, 7), (65536, 3), (89888, 5),
    (108536, 7), (108544, 3), (131072, 19), (179776, 3),
    (217072, 3), (217088, 5), (262144, 3), (297754, 3),
    (359552, 251), (434144, 23), (434176, 3), (524288, 5),
    (595508, 5)
  ] else
  if q = 1736191 then [
    (2, 11), (4, 3), (8, 17), (16, 3),
    (32, 7), (64, 3), (106, 3), (212, 17),
    (256, 3), (424, 3), (512, 163), (848, 241),
    (1024, 3), (1696, 3), (2048, 7), (3392, 7),
    (4096, 3), (5618, 7), (6784, 3), (8192, 41),
    (11236, 3), (16384, 3), (22472, 29), (27134, 41),
    (27136, 3), (32768, 23), (44944, 3), (54268, 3),
    (54272, 17), (65536, 3), (89888, 151), (108536, 5),
    (108544, 3), (131072, 7), (179776, 3), (217072, 3),
    (217088, 7), (262144, 3), (297754, 3), (359552, 7),
    (434144, 7), (434176, 3), (524288, 17)
  ] else
  []

private def PairSourceCheck (q r : ℕ) : Prop :=
  ∀ i : Fin 25, ∀ j : Fin 5, 0 < (i : ℕ) →
    let k := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * r
    let p := q * k - 1
    k < pair1462SourceThreshold q → ¬ q ∣ k →
      p ∈ pair1462SourceExceptions q ∨
      let f := ((pairSourceCertificates q).find? fun t => t.1 == k).getD (0, 1) |>.2
      1 < f ∧ f < p ∧ f ∣ p

set_option maxHeartbeats 6000000 in
private theorem checked_pair_sources :
    ∀ q ∈ pair1462SourceTargets, ∀ r ∈ remainingFactors, PairSourceCheck q r := by
  intro q hq r hr
  simp only [pair1462SourceTargets, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [remainingFactors, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases hq with rfl | rfl | rfl | rfl | rfl) <;> unfold PairSourceCheck <;> decide +kernel

private theorem no_pair_source_in_chain :
    ∀ q ∈ pair1462SourceTargets, ∀ p ∈ complete8191SourceChainCore, ¬ q ∣ p + 1 := by
  decide +kernel

/-- Five explicit source classifications in the complete 8191 branch with
152450047 and both 1462302223 and 2944909171 present. -/
theorem source_cases_after_1462302223_and_2944909171 {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3div : 3 ∣ m / 2)
    (hPair : coreAfter1462302223And2944909171 ⊆ P)
    (hqT : q ∈ pair1462SourceTargets) (hq : q ∈ P) (hp : p ∈ P) (hd : q ∣ p + 1) :
    p ∈ pair1462SourceExceptions q ∨ q * pair1462SourceThreshold q - 1 ≤ p := by
  by_cases hfar : q * pair1462SourceThreshold q - 1 ≤ p
  · exact Or.inr hfar
  left
  have hCore := all_pair_core_primes_present hPair
  have hcut : ∀ a ∈ P, a ∉ complete8191SourceChainCore → 130634420 ≤ a := by
    intro a ha haC
    exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 130634419) hP (by norm_num) E hCore
      pair_core_abundancy a ha haC)
  have hpC : p ∉ complete8191SourceChainCore := fun h => no_pair_source_in_chain q hqT p h hd
  have hq53 := (show ∀ q ∈ pair1462SourceTargets, q ≠ 53 by decide) q hqT
  obtain ⟨k, hk⟩ := hd
  have hlim : k < pair1462SourceThreshold q := by
    by_contra! hlarge
    have hle := Nat.mul_le_mul_left q hlarge
    omega
  have hBound := (show ∀ q ∈ pair1462SourceTargets, pair1462SourceThreshold q ≤ 33554432 by decide) q hqT
  obtain ⟨hnq, i, j, r, hi0, hi, hj, hr, hform⟩ :=
    source_cofactor_after_1462_pair hP E hm4 h3div hCore hcut hp hpC hq hq53 hk (hlim.trans_le hBound)
  have hEq : p = q * (2 ^ i * 53 ^ j * r) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  rcases checked_pair_sources q hqT r hr ⟨i, hi⟩ ⟨j, hj⟩ hi0 (hform ▸ hlim) (hform ▸ hnq) with hin | hf
  · exact hEq.symm ▸ hin
  · exact (Nat.not_prime_of_dvd_of_lt hf.2.2 hf.1 hf.2.1 (hEq ▸ (hP p hp).1)).elim

end OMA.Erdos1052Z53With421.Branch8191
