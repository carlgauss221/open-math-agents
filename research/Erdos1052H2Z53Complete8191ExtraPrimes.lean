import Erdos1052H2Z53Complete8191SourceChain
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

open private core_subset from Erdos1052H2Z53Without6781
open private twice_prime_le_of_dvd from Erdos1052H2Z53Complete8191Suppliers

private def remainingFactors : Finset ℕ :=
  {1, 13567, 430783, 1048573, 1438207, 1724413, 1736191, 13891081}

private theorem assigned_source_of_small_core_prime :
    ∀ r ∈ complete8191SourceChainCore, r ∉ remainingFactors → r ≠ 5 → r ≠ 13 →
      ∃ t ∈ complete8191SourceChainCore, r ∣ t + 1 := by
  decide +kernel

private theorem remaining_nonunit_large :
    ∀ r ∈ remainingFactors, r ≠ 1 → 13567 ≤ r := by decide

/-- The only possible extra simple primes in the next interval. -/
def smallExtraComplete8191 : Finset ℕ := {152450047, 222232447, 252495391}

private def certificates : List (ℕ × ℕ) := [
  (134217343, 13), (134217727, 7), (152438811, 3), (152449941, 3),
  (182651991, 3), (182787777, 3), (184036245, 3), (184077055, 5),
  (184090495, 5), (184090623, 3), (220560895, 5), (220724863, 8317),
  (222257295, 3), (222281727, 3), (222297475, 5), (222298111, 7)
]

private def CofactorCertificate (r : ℕ) : Prop :=
  ∀ i : Fin 28, ∀ j : Fin 5, 0 < (i : ℕ) →
    let k := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * r
    let p := k - 1
    130634420 ≤ p → p < 261268839 →
      p ∈ smallExtraComplete8191 ∨
      let f := ((certificates.find? fun t => t.1 == p).getD (0, 1)).2
      1 < f ∧ f < p ∧ f ∣ p

set_option maxHeartbeats 4000000 in
private theorem checked_cofactors : ∀ r ∈ remainingFactors, CofactorCertificate r := by
  intro r hr
  simp only [remainingFactors, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold CofactorCertificate <;> decide +kernel

private theorem pair_product_excess :
    ∀ p ∈ smallExtraComplete8191, ∀ q ∈ smallExtraComplete8191, p ≠ q →
      (2 : ℚ) ≤ (1 + 1 / (p : ℚ)) * (1 + 1 / (q : ℚ)) *
        (∏ x ∈ complete8191SourceChainCore, (1 + 1 / (x : ℚ))) := by
  decide +kernel

/-- The lower bound for any further simple prime once a small extra appears. -/
def floorAfterSmallExtraComplete8191 (p : ℕ) : ℕ :=
  if p = 152450047 then 912887941 else if p = 222232447 then 316941397 else 270673937

private theorem extra_floor_product :
    ∀ p ∈ smallExtraComplete8191,
      (2 : ℚ) ≤ (1 + 1 / ((floorAfterSmallExtraComplete8191 p - 1 : ℕ) : ℚ)) *
        (∏ x ∈ insert p complete8191SourceChainCore, (1 + 1 / (x : ℚ))) := by
  decide +kernel

private theorem disjoint_small_extras :
    ∀ p ∈ smallExtraComplete8191, p ∉ complete8191SourceChainCore := by decide

set_option maxHeartbeats 2000000 in
/-- Below 261268839, the enlarged 8191 core admits only three candidate extra primes
and cannot contain two of them. A small extra raises the floor for all further primes. -/
theorem small_extra_cases_of_complete_8191_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) :
    (∀ p ∈ P, p ∉ complete8191SourceChainCore → p < 261268839 → p ∈ smallExtraComplete8191) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ∈ smallExtraComplete8191 → q ∈ smallExtraComplete8191 → p = q) ∧
      ∀ p ∈ P, p ∈ smallExtraComplete8191 →
        ∀ q ∈ P, q ∉ insert p complete8191SourceChainCore → floorAfterSmallExtraComplete8191 p ≤ q := by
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

  have hz : Nat.Prime 53 := by norm_num
  have hcut := (additional_prime_ge_130634420_of_complete_8191_1048573 hP hzP E hm4 hm he h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P).1
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) := fun r hr hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h5no := (setup5 hP hz (by decide) E hm4).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hpC hhi
    have hlo := hcut p hp hpC
    have hEven : 2 ∣ p + 1 := by
      have hOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
      omega
    have hR {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) (hd : r ∣ p + 1) :
        r ∈ remainingFactors := by
      have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hd
      have h2r := twice_prime_le_of_dvd hr hr2 (Nat.succ_pos p) hEven hd
      have hrC : r ∈ complete8191SourceChainCore := by
        by_contra hrC
        have h := hcut r hrP hrC
        omega
      by_contra hrR
      have hr5 : r ≠ 5 := fun he => h5no p hp (he ▸ hd)
      have hr13 : r ≠ 13 := fun he =>
        three_not_dvd_half_of_supplier_13 hP E hm4 hp (he ▸ hd) h3div
      obtain ⟨s, hs, hrd⟩ := assigned_source_of_small_core_prime r hrC hrR hr5 hr13
      exact hpC ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hCore hs) hd hrd).symm ▸ hs)
    have hf : ∃ i j r, r ∈ remainingFactors ∧ p + 1 = 2 ^ i * 53 ^ j * r := by
      by_cases hs : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ p + 1
      · obtain ⟨r, hr, hr2, hr53, hd⟩ := hs
        obtain ⟨u, hu⟩ := hd
        have huPos : 0 < u := by
          by_contra! hn
          simp [Nat.eq_zero_of_le_zero hn] at hu
        have huEven := (Nat.prime_two.dvd_mul.mp (hu ▸ hEven)).resolve_left
          (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)
        have hrR := hR hr hr2 hr53 (show r ∣ p + 1 from ⟨u, hu⟩)
        have huFactors : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ u → s = 53 := by
          intro s hs hs2 hsu
          by_contra hs53
          have hsR := hR hs hs2 hs53 (hu.symm ▸ hsu.mul_left r)
          have h2s := twice_prime_le_of_dvd hs hs2 huPos huEven hsu
          have h2rs := Nat.mul_le_mul (remaining_nonunit_large r hrR hr.ne_one)
            ((Nat.mul_le_mul_left 2 (remaining_nonunit_large s hsR hs.ne_one)).trans h2s)
          omega
        obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt huPos) huFactors
        exact ⟨i,j,r,hrR, by rw [hu, hform, Nat.mul_comm r]⟩
      · obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p)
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
    have hi : i < 28 := by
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
    have hpEq : p = 2 ^ i * 53 ^ j * r - 1 := by omega
    rcases checked_cofactors r hr ⟨i,hi⟩ ⟨j,hj⟩ hi0 (hpEq ▸ hlo) (hpEq ▸ hhi) with hin | hf
    · exact hpEq.symm ▸ hin
    · exact (Nat.not_prime_of_dvd_of_lt hf.2.2 hf.1 hf.2.1 (hpEq ▸ (hP p hp).1)).elim
  · intro p hp q hq hpS hqS
    by_contra hn
    have hprod := pair_product_excess p hpS q hqS hn
    have hps := disjoint_small_extras p hpS
    have hqs := disjoint_small_extras q hqS
    have hPQ : insert p (insert q complete8191SourceChainCore) ⊆ P :=
      Finset.insert_subset hp (Finset.insert_subset hq hCore)
    have hPQS : p ∉ insert q complete8191SourceChainCore :=
      fun hh => (Finset.mem_insert.mp hh).elim hn hps
    have hprod' : (2 : ℚ) ≤ ∏ x ∈ insert p (insert q complete8191SourceChainCore),
        (1 + 1 / (x : ℚ)) := by
      rw [Finset.prod_insert hPQS, Finset.prod_insert hqs, ← mul_assoc]
      exact hprod
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.lower_kill hP hz E hPQ hprod'

  · intro p hp hps q hq hqC
    have hS := Finset.insert_subset hp hCore
    have hlt := lower_prod_cutoff hP hz E hS (extra_floor_product p hps) q hq hqC
    omega

end OMA.Erdos1052Z53With421.Branch8191
