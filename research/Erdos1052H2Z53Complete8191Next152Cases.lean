import Erdos1052H2Z53Complete8191NextAfter152450047

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 lower_kill)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

open private twice_prime_le_of_dvd from Erdos1052H2Z53Complete8191Suppliers

/-- The complete 8191 source chain expanded by the exclusive extra 152450047. -/
def coreAfter152450047 : Finset ℕ := insert 152450047 complete8191SourceChainCore

private def availableFactors : Finset ℕ :=
  {1, 13567, 430783, 1048573, 1438207, 1724413, 1736191, 13891081, 152450047}

private theorem assigned_core_sources :
    ∀ q ∈ coreAfter152450047, q ∉ availableFactors → q ≠ 5 → q ≠ 13 →
      ∃ p ∈ coreAfter152450047, q ∣ p + 1 := by
  decide +kernel

private theorem distinct_available_product :
    ∀ r ∈ availableFactors, ∀ s ∈ availableFactors,
      r ≠ 1 → s ≠ 1 → r ≠ s → 4294967296 ≤ r * (2 * s) := by
  decide +kernel

private def nextPrimeCertificates : List (ℕ × ℕ) := [
  (1009981567, 7), (1073738751, 3), (1073741823, 3), (1219510495, 5),
  (1219599535, 5), (1219600375, 5), (1219600383, 3), (1461215935, 5),
  (1472289967, 241), (1472454585, 3), (1472616447, 3), (1472723967, 3),
  (1472724991, 577), (1672781971, 7), (1764487167, 3), (1765798911, 3),
  (1777859583, 3), (1778253823, 463), (1778379807, 3), (1778384895, 3),
  (2019963135, 3), (2420138893, 197), (2439020991, 3), (2439199071, 3),
  (2439200751, 3), (2439200767, 14197), (2922431871, 3), (2924604447, 3),
  (2944579935, 3), (2945232895, 5), (2945447935, 5), (2945449983, 3),
  (3345563943, 3), (3528974335, 5), (3531597823, 13), (3555719167, 7),
  (3556116735, 3), (3556507647, 3), (3556759615, 5), (3556769791, 47),
  (4039628517, 3), (4039926271, 7841), (4294955007, 3)
]

private def NextPrimeCertificate (r : ℕ) : Prop :=
  ∀ i : Fin 32, ∀ j : Fin 6, 0 < (i : ℕ) →
    let p := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * r - 1
    912887941 ≤ p → p < 4294967295 →
      p ∈ nextCandidatesAfter152450047 ∨
      let d := ((nextPrimeCertificates.find? fun t => t.1 == p).getD (0, 1)).2
      1 < d ∧ d < p ∧ d ∣ p

set_option maxHeartbeats 4500000 in
private theorem checked_next_primes : ∀ r ∈ availableFactors, NextPrimeCertificate r := by
  intro r hr
  simp only [availableFactors, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold NextPrimeCertificate <;> decide +kernel

private theorem new_prime_not_in_core :
    ∀ p ∈ nextCandidatesAfter152450047, p ∉ coreAfter152450047 := by decide

set_option maxHeartbeats 2500000 in
/-- The least simple prime beyond the complete core with 152450047
is one of the five candidates required by the balance. -/
theorem least_prime_after_complete_8191_with_152450047 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (h3div : 3 ∣ m / 2) (h20 : m % 20 ≠ 10)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) (h152450047P : 152450047 ∈ P) :
    ∃ p ∈ P, p ∈ nextCandidatesAfter152450047 ∧
      ∀ r ∈ P, r ∉ coreAfter152450047 → p ≤ r := by
  classical
  have he5 : 5 ≤ e := by omega
  have hCore : coreAfter152450047 ⊆ P := Finset.insert_subset h152450047P
    (complete8191SourceChainCore_subset hP hzP E hm4 hm he5 h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P)
  obtain ⟨q, hqS, hq⟩ := exists_next_source_of_complete_8191_with_152450047 hP hzP E hm4 hm he h3div h20
    h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P h152450047P
  let T := P \ coreAfter152450047
  have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hq, new_prime_not_in_core q hqS⟩
  have hT : T.Nonempty := ⟨q, hqT⟩
  let p := T.min' hT
  obtain ⟨hp, hpC⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  have hmin : ∀ r ∈ P, r ∉ coreAfter152450047 → p ≤ r :=
    fun r hr hrC => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrC⟩)
  have hhi : p < 4294967295 :=
    (hmin q hq (new_prime_not_in_core q hqS)).trans_lt
      ((show ∀ t ∈ nextCandidatesAfter152450047, t < 4294967295 by decide) q hqS)
  have hFloor := (small_extra_cases_of_complete_8191_1048573 hP hzP E hm4 hm he5 h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P).2.2
  have hlo : 912887941 ≤ p := hFloor 152450047 h152450047P (by decide) p hp hpC
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) := fun r hr hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h5no := (setup5 hP hz (by decide) E hm4).2.2.1
  have hEven : 2 ∣ p + 1 := by
    have hOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    omega
  have hR {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) (hd : r ∣ p + 1) :
      r ∈ availableFactors := by
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hd
    have h2r := twice_prime_le_of_dvd hr hr2 (Nat.succ_pos p) hEven hd
    have hrC : r ∈ coreAfter152450047 := by
      by_contra hrC
      have h := hmin r hrP hrC
      omega
    by_contra hrR
    have hr5 : r ≠ 5 := fun he => h5no p hp (he ▸ hd)
    have hr13 : r ≠ 13 := fun he =>
      three_not_dvd_half_of_supplier_13 hP E hm4 hp (he ▸ hd) h3div
    obtain ⟨s, hs, hrd⟩ := assigned_core_sources r hrC hrR hr5 hr13
    have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hCore hs) hd hrd
    apply hpC
    change p ∈ coreAfter152450047
    rwa [heq]
  have hf : ∃ i j r, r ∈ availableFactors ∧ p + 1 = 2 ^ i * 53 ^ j * r := by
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
        by_cases hsame : r = s
        · subst s
          exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp
            (hu.symm ▸ Nat.mul_dvd_mul_left r hsu)
        · have h2s := twice_prime_le_of_dvd hs hs2 huPos huEven hsu
          have hl := distinct_available_product r hrR s hsR hr.ne_one hs.ne_one hsame
          have hb := hl.trans (Nat.mul_le_mul_left r h2s)
          omega
      obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt huPos) huFactors
      exact ⟨i,j,r,hrR, by rw [hu, hform, Nat.mul_comm r]⟩
    · obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p)
        (fun r hr hr2 hd => Classical.byContradiction fun hn => hs ⟨r,hr,hr2,hn,hd⟩)
      exact ⟨i,j,1, by decide, by simpa only [Nat.mul_one] using hform⟩
  obtain ⟨i,j,r,hr,hform⟩ := hf
  have hrOdd : ¬ 2 ∣ r := (show ∀ a ∈ availableFactors, ¬ 2 ∣ a by decide) r hr
  have hrPos : 0 < r := (show ∀ a ∈ availableFactors, 0 < a by decide) r hr
  have hi0 : 0 < i := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero, one_mul] at hform
    rcases Nat.prime_two.dvd_mul.mp (hform ▸ hEven) with hd | hd
    · exact (by decide : ¬ 2 ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hd)
    · exact hrOdd hd
  have hi : i < 32 := by
    by_contra! hn
    have hab := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have hb := Nat.le_mul_of_pos_right (2 ^ i) (show 0 < 53 ^ j * r from
      Nat.mul_pos (by positivity) hrPos)
    rw [← Nat.mul_assoc, ← hform] at hb
    omega
  have hj : j < 6 := by
    by_contra! hn
    have hab := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hn
    have hb := Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i)
    have hc := Nat.le_mul_of_pos_right (2 ^ i * 53 ^ j) hrPos
    rw [← hform] at hc
    omega
  have hpEq : p = 2 ^ i * 53 ^ j * r - 1 := by omega
  refine ⟨p, hp, ?_, hmin⟩
  rcases checked_next_primes r hr ⟨i,hi⟩ ⟨j,hj⟩ hi0 (hpEq ▸ hlo) (hpEq ▸ hhi) with hin | hf
  · exact hpEq.symm ▸ hin
  · exact (Nat.not_prime_of_dvd_of_lt hf.2.2 hf.1 hf.2.1 (hpEq ▸ (hP p hp).1)).elim

/-- The further-prime cutoff for each possible pair of next primes, in increasing order. -/
def floorAfterTwoNextPrimes (p q : ℕ) : ℕ :=
  if p = 1462302223 ∧ q = 2944909171 then 13888408228 else
  if p = 1778058367 ∧ q = 2147477503 then 14847623083 else
  if p = 1778058367 ∧ q = 2147483647 then 14847329387 else
  if p = 2147477503 ∧ q = 2147483647 then 6093815736 else
  if p = 2147477503 ∧ q = 2944909171 then 3445982090 else
  if p = 2147483647 ∧ q = 2944909171 then 3445966270 else 0

private theorem numerical_pair_cases :
    ∀ p ∈ nextCandidatesAfter152450047, ∀ q ∈ nextCandidatesAfter152450047, p < q →
      (p = 1778058367 ∧ q = 2944909171) ∨
      (2 : ℚ) ≤ ∏ x ∈ insert p (insert q coreAfter152450047), (1 + 1 / (x : ℚ)) ∨
      (0 < floorAfterTwoNextPrimes p q ∧
        (2 : ℚ) ≤ (1 + 1 / ((floorAfterTwoNextPrimes p q - 1 : ℕ) : ℚ)) *
          ∏ x ∈ insert p (insert q coreAfter152450047), (1 + 1 / (x : ℚ))) := by
  decide +kernel

/-- Only six pairs of the five next candidates can coexist. Each pair raises the
cutoff beyond the entire candidate list, so no third candidate is possible. -/
theorem next_pair_cutoffs_after_152450047 {m e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hCore : coreAfter152450047 ⊆ P)
    (hp : p ∈ P) (hq : q ∈ P) (hpC : p ∈ nextCandidatesAfter152450047)
    (hqC : q ∈ nextCandidatesAfter152450047) (hpq : p < q) :
    0 < floorAfterTwoNextPrimes p q ∧
      (∀ r ∈ P, r ∉ insert p (insert q coreAfter152450047) → floorAfterTwoNextPrimes p q ≤ r) ∧
      ∀ r ∈ P, r ∈ nextCandidatesAfter152450047 → r = p ∨ r = q := by
  have hz : Nat.Prime 53 := by norm_num
  have hPQ := Finset.insert_subset hp (Finset.insert_subset hq hCore)
  rcases numerical_pair_cases p hpC q hqC hpq with ⟨rfl, rfl⟩ | hbad | ⟨hpos,hprod⟩
  · have hK : ∀ a : ℕ, a.Prime → a ∣ 53 ^ e → a ∈ ({53} : Finset ℕ) := fun a ha hd =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq ha hz).mp (ha.dvd_of_dvd_pow hd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have hc : 13891081 ∈ P := hCore (by decide)
    exact (by decide : (1778058367 : ℕ) ≠ 2944909171)
      (F3 13891081 (hP _ hc).1 (by decide) (by decide) _ hp _ hq (by decide) (by decide)) |>.elim
  · exact (lower_kill hP hz E hPQ hbad).elim
  have hfloor : ∀ r ∈ P, r ∉ insert p (insert q coreAfter152450047) → floorAfterTwoNextPrimes p q ≤ r := by
    intro r hr hrS
    have h := lower_prod_cutoff hP hz E hPQ hprod r hr hrS
    omega
  refine ⟨hpos, hfloor, ?_⟩
  intro r hr hrC
  by_contra! hnot
  have hrS : r ∉ insert p (insert q coreAfter152450047) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hnot.1, hnot.2, new_prime_not_in_core r hrC⟩
  have hNum : ∀ a ∈ nextCandidatesAfter152450047, ∀ b ∈ nextCandidatesAfter152450047,
      0 < floorAfterTwoNextPrimes a b → ∀ c ∈ nextCandidatesAfter152450047,
        c < floorAfterTwoNextPrimes a b := by decide +kernel
  exact (not_le_of_gt (hNum p hpC q hqC hpos r hrC)) (hfloor r hr hrS)

end OMA.Erdos1052Z53With421.Branch8191
