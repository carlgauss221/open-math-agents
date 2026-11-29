import Erdos1052H2Z53Complete8191ExtraPrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private core_subset from Erdos1052H2Z53Without6781
open private twice_prime_le_of_dvd from Erdos1052H2Z53Complete8191Suppliers
open private remainingFactors assigned_source_of_small_core_prime
  from Erdos1052H2Z53Complete8191ExtraPrimes

/-- All the simple primes in the complete source chain belong to P. -/
theorem complete8191SourceChainCore_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) : complete8191SourceChainCore ⊆ P := by
  obtain ⟨h430783P, h1438207P, h1724413P, h1736191P, h3472771P⟩ :=
    mem_required_sources_of_complete_8191_1048573 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  obtain ⟨h6945541P, h13891081P⟩ :=
    mem_6945541_and_13891081_of_complete_8191_1048573 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  have h862207P := mem_862207_of_complete_524287 hP hzP E hm4 hm (by omega) h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P
  have hCore0 := core_subset hP hzP E hm4 hm (by omega) h127P h421P h3391P h8191P
  have hCore : complete8191SourceChainCore ⊆ P := by
    intro p hp
    simp only [complete8191SourceChainCore, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact hCore0 (by decide)

  exact hCore

/-- A short cofactor has at most one available odd chain prime besides 53. -/
private theorem short_source_cofactor_after_chain {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3div : 3 ∣ m / 2)
    (hCore : complete8191SourceChainCore ⊆ P)
    (hcut : ∀ r ∈ P, r ∉ complete8191SourceChainCore → 130634420 ≤ r)
    (hp : p ∈ P) (hpC : p ∉ complete8191SourceChainCore)
    (hq : q ∈ P) (hq53 : q ≠ 53)
    (hk : p + 1 = q * k) (hlim : k < 1500000) :
    ¬ q ∣ k ∧ ∃ i j r, 0 < i ∧ i < 21 ∧ j < 4 ∧ r ∈ ({1, 13567, 430783} : Finset ℕ) ∧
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
      r = 13567 ∨ r = 430783 := by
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
    simp only [remainingFactors, Finset.mem_insert, Finset.mem_singleton] at hrR
    have hrone := hr.one_lt
    omega
  have hf : ∃ i j r, r ∈ ({1, 13567, 430783} : Finset ℕ) ∧ k = 2 ^ i * 53 ^ j * r := by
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
        have hrlo : 13567 ≤ r := by omega
        have hslo : 13567 ≤ s := by omega
        have h2rs := Nat.mul_le_mul hrlo ((Nat.mul_le_mul_left 2 hslo).trans h2s)
        omega
      obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt huPos) huFactors
      refine ⟨i, j, r, ?_, by rw [hu, hform, Nat.mul_comm r]⟩
      rcases hrR with rfl | rfl <;> decide
    · obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkPos)
        (fun r hr hr2 hd => Classical.byContradiction fun hn => hs ⟨r,hr,hr2,hn,hd⟩)
      exact ⟨i,j,1, by decide, by simpa only [Nat.mul_one] using hform⟩
  obtain ⟨i,j,r,hr,hform⟩ := hf
  have hrOdd : ¬ 2 ∣ r := (show ∀ a ∈ ({1, 13567, 430783} : Finset ℕ), ¬ 2 ∣ a by decide) r hr
  have hrPos : 0 < r := (show ∀ a ∈ ({1, 13567, 430783} : Finset ℕ), 0 < a by decide) r hr
  have hi0 : 0 < i := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero, one_mul] at hform
    rcases Nat.prime_two.dvd_mul.mp (hform ▸ hEven) with hd | hd
    · exact (by decide : ¬ 2 ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hd)
    · exact hrOdd hd
  have hi : i < 21 := by
    by_contra! hn
    have hab := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have hb := Nat.le_mul_of_pos_right (2 ^ i) (show 0 < 53 ^ j * r from
      Nat.mul_pos (by positivity) hrPos)
    rw [← Nat.mul_assoc, ← hform] at hb
    omega
  have hj : j < 4 := by
    by_contra! hn
    have hab := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hn
    have hb := Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i)
    have hc := Nat.le_mul_of_pos_right (2 ^ i * 53 ^ j) hrPos
    rw [← hform] at hc
    omega
  exact ⟨hnq, i, j, r, hi0, hi, hj, hr, hform⟩

/-- The finite set of chain primes whose sources are tested. -/
def sourceClosureTargets : Finset ℕ :=
  {13567, 430783, 1736191, 1048573, 1438207, 1724413, 13891081, 304899883, 1462302223, 1778058367, 2944909171, 2147477503}

/-- The cofactor threshold for each tested source. -/
def sourceClosureThreshold (q : ℕ) : ℕ :=
  if q = 13567 then 1474166 else
  if q = 430783 then 46428 else
  if q = 1736191 then 11520 else
  if q = 1048573 then 4097 else
  if q = 1438207 then 425 else
  if q = 1724413 then 1697 else
  if q = 13891081 then 257 else
  254

/-- Prime source exceptions below the corresponding cofactor threshold. -/
def sourceClosureExceptions (q : ℕ) : Finset ℕ :=
  if q = 13567 then {46019263} else
  if q = 1736191 then {222232447} else
  if q = 1048573 then {2147477503} else
  if q = 1438207 then {304899883} else
  if q = 1724413 then {1462302223} else
  if q = 13891081 then {1778058367, 2944909171} else
  ∅

private def sourceClosureCertificates (q : ℕ) : List (ℕ × ℕ) :=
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
    (1191016, 3), (1438208, 5)
  ] else
  if q = 430783 then [
    (2, 5), (4, 3), (8, 211), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 19),
    (212, 5), (256, 3), (424, 3), (512, 5),
    (848, 11), (1024, 3), (1696, 3), (2048, 13),
    (3392, 5), (4096, 3), (5618, 197), (6784, 3),
    (8192, 5), (11236, 3), (13568, 79), (16384, 3),
    (22472, 5), (27134, 31), (27136, 3), (32768, 37),
    (44944, 3)
  ] else
  if q = 1736191 then [
    (2, 11), (4, 3), (8, 17), (16, 3),
    (32, 7), (64, 3), (106, 3), (212, 17),
    (256, 3), (424, 3), (512, 163), (848, 241),
    (1024, 3), (1696, 3), (2048, 7), (3392, 7),
    (4096, 3), (5618, 7), (6784, 3), (8192, 41),
    (11236, 3)
  ] else
  if q = 1048573 then [
    (2, 5), (4, 3), (8, 7), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 13),
    (212, 5), (256, 3), (424, 3), (512, 5),
    (848, 7), (1024, 3), (1696, 3), (3392, 5),
    (4096, 3)
  ] else
  if q = 1438207 then [
    (2, 709), (4, 3), (8, 5), (16, 3),
    (32, 29), (64, 3), (106, 3), (128, 5),
    (256, 3), (424, 3)
  ] else
  if q = 1724413 then [
    (2, 5), (4, 3), (8, 43), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 8317),
    (212, 5), (256, 3), (424, 3), (512, 5),
    (1024, 3), (1696, 3)
  ] else
  if q = 13891081 then [
    (2, 11), (4, 3), (8, 7), (16, 3),
    (32, 4723), (64, 3), (106, 3), (256, 3)
  ] else
  if q = 304899883 then [
    (2, 5), (4, 3), (8, 7), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 929),
    (212, 5)
  ] else
  if q = 1462302223 then [
    (2, 5), (4, 3), (8, 13), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 7),
    (212, 5)
  ] else
  if q = 1778058367 then [
    (2, 13), (4, 3), (8, 5), (16, 3),
    (32, 99349), (64, 3), (106, 3), (128, 5),
    (212, 29803)
  ] else
  if q = 2944909171 then [
    (2, 11), (4, 3), (8, 7), (16, 3),
    (32, 31), (64, 3), (106, 3), (128, 454303),
    (212, 276637)
  ] else
  if q = 2147477503 then [
    (2, 5), (4, 3), (8, 29), (16, 3),
    (32, 5), (64, 3), (106, 3), (128, 1511),
    (212, 5)
  ] else
  []

private def SourceClosureCheck (q r : ℕ) : Prop :=
  ∀ i : Fin 21, ∀ j : Fin 4, 0 < (i : ℕ) →
    let k := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * r
    let p := q * k - 1
    k < sourceClosureThreshold q → ¬ q ∣ k →
      p ∈ sourceClosureExceptions q ∨
      let f := ((sourceClosureCertificates q).find? fun t => t.1 == k).getD (0, 1) |>.2
      1 < f ∧ f < p ∧ f ∣ p

set_option maxHeartbeats 6000000 in
private theorem checked_source_closure :
    ∀ q ∈ sourceClosureTargets, ∀ r ∈ ({1, 13567, 430783} : Finset ℕ), SourceClosureCheck q r := by
  intro q hq r hr
  simp only [sourceClosureTargets, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;>
    (rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> unfold SourceClosureCheck <;> decide +kernel

private theorem no_source_in_chain_core :
    ∀ q ∈ sourceClosureTargets, ∀ p ∈ complete8191SourceChainCore, ¬ q ∣ p + 1 := by
  decide +kernel

/-- All the simple source cases used in the balance after the 13891081 cutoff. -/
theorem supplier_cases_after_complete8191_source_chain {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3div : 3 ∣ m / 2)
    (hCore : complete8191SourceChainCore ⊆ P)
    (hcut : ∀ r ∈ P, r ∉ complete8191SourceChainCore → 130634420 ≤ r)
    (hqT : q ∈ sourceClosureTargets) (hq : q ∈ P) (hp : p ∈ P) (hd : q ∣ p + 1) :
    p ∈ sourceClosureExceptions q ∨ q * sourceClosureThreshold q - 1 ≤ p := by
  by_cases hfar : q * sourceClosureThreshold q - 1 ≤ p
  · exact Or.inr hfar
  left
  have hpC : p ∉ complete8191SourceChainCore := fun h => no_source_in_chain_core q hqT p h hd
  have hq53 := (show ∀ q ∈ sourceClosureTargets, q ≠ 53 by decide) q hqT
  obtain ⟨k, hk⟩ := hd
  have hlim : k < sourceClosureThreshold q := by
    by_contra! hlarge
    have hle := Nat.mul_le_mul_left q hlarge
    omega
  have hbound := (show ∀ q ∈ sourceClosureTargets, sourceClosureThreshold q ≤ 1500000 by decide) q hqT
  obtain ⟨hnq, i, j, r, hi0, hi, hj, hr, hform⟩ :=
    short_source_cofactor_after_chain hP E hm4 h3div hCore hcut hp hpC hq hq53 hk (hlim.trans_le hbound)
  have hEq : p = q * (2 ^ i * 53 ^ j * r) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  rcases checked_source_closure q hqT r hr ⟨i,hi⟩ ⟨j,hj⟩ hi0 (hform ▸ hlim) (hform ▸ hnq) with hin | hf
  · exact hEq.symm ▸ hin
  · exact (Nat.not_prime_of_dvd_of_lt hf.2.2 hf.1 hf.2.1 (hEq ▸ (hP p hp).1)).elim

end OMA.Erdos1052Z53With421.Branch8191
