import Erdos1052H2Z53Complete8191Pair1462Balance

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 lower_kill)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

open private twice_prime_le_of_dvd from Erdos1052H2Z53Complete8191Suppliers

private def availableLargeFactors : Finset ℕ := {1, 430783, 1048573, 1438207, 1736191, 152450047, 1462302223, 2944909171}

private def availableFactors : Finset ℕ := insert 13567 availableLargeFactors

private def coefficients : Finset ℕ := {1, 13567, 430783, 1048573, 1438207, 1736191, 152450047, 1462302223, 2944909171, 5844432961, 14225989891, 19512154369}

private theorem assigned_pair_sources :
    ∀ q ∈ coreAfter1462302223And2944909171, q ∉ availableFactors → q ≠ 5 → q ≠ 13 →
      ∃ p ∈ coreAfter1462302223And2944909171, q ∣ p + 1 := by decide +kernel

private theorem coefficient_cases :
    ∀ a ∈ ({1, 13567} : Finset ℕ), ∀ b ∈ availableLargeFactors,
      2 * (a * b) ≤ 46755463688 → a * b ∈ coefficients := by decide +kernel

private theorem all_coefficients_odd : ∀ a ∈ coefficients, ¬ 2 ∣ a := by decide

private theorem all_coefficients_positive : ∀ a ∈ coefficients, 0 < a := by decide

private theorem large_factor_shape {u : ℕ} (hu : 0 < u) (hEven : 2 ∣ u) (hhi : u ≤ 46755463688)
    (hF : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 → q ∣ u → q ∈ availableLargeFactors) :
    ∃ i j b, b ∈ availableLargeFactors ∧ u = 2 ^ i * 53 ^ j * b := by
  have hMin : ∀ q ∈ availableLargeFactors, q ≠ 1 → 430783 ≤ q := by decide
  by_cases hs : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ u
  · obtain ⟨r, hr, hr2, hr53, hd⟩ := hs
    obtain ⟨v, hv⟩ := hd
    have hvPos : 0 < v := by
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hv
      omega
    have hvEven := (Nat.prime_two.dvd_mul.mp (hv ▸ hEven)).resolve_left
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)
    have hrF := hF r hr hr2 hr53 (show r ∣ u from ⟨v, hv⟩)
    have hRest : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ v → s = 53 := by
      intro s hs hs2 hsv
      by_contra hs53
      have hsF := hF s hs hs2 hs53 (hv.symm ▸ hsv.mul_left r)
      have h2s := twice_prime_le_of_dvd hs hs2 hvPos hvEven hsv
      have hb := Nat.mul_le_mul (hMin r hrF hr.ne_one)
        ((Nat.mul_le_mul_left 2 (hMin s hsF hs.ne_one)).trans h2s)
      omega
    obtain ⟨i,j,hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hvPos) hRest
    exact ⟨i,j,r,hrF,by rw [hv, hform, Nat.mul_comm r]⟩
  · obtain ⟨i,j,hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hu)
        (fun r hr hr2 hd => Classical.byContradiction fun hn => hs ⟨r,hr,hr2,hn,hd⟩)
    exact ⟨i,j,1, by decide, by simpa only [Nat.mul_one] using hform⟩

private def certificates : List (ℕ × ℕ) := [
  (14115897343, 37), (14222876671, 41), (14226030591, 3), (14227038463, 11),
  (14227079167, 7), (16158514071, 3), (16159693851, 3), (16159704981, 3),
  (16159705087, 5743), (17179820031, 3), (17179869183, 3), (19361111151, 3),
  (19507842075, 3), (19512167935, 5), (19513592575, 5), (19513606015, 5),
  (19513606143, 3), (23377731843, 3), (23379454975, 5), (23396835567, 3),
  (23559273367, 7), (23561863167, 3), (23563532455, 5), (23563583487, 3),
  (23563599871, 7), (26764511551, 59), (28231794687, 3), (28445753343, 3),
  (28452061183, 7), (28454076927, 3), (28454158335, 3), (32317028143, 359),
  (32319387703, 18049), (32319409963, 19), (32319410175, 3), (34359640063, 7),
  (34359738367, 31), (39015684151, 29), (39024308737, 277), (39024335871, 3),
  (39027185151, 3), (39027212031, 3), (39027212287, 7), (44328722257, 8807)
]

private def LeastPrimeCheck (r : ℕ) : Prop :=
  ∀ i : Fin 36, ∀ j : Fin 7, 0 < (i : ℕ) →
    let p := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * r - 1
    13888408228 ≤ p → p ≤ 46755463687 →
      p ∈ nextCandidatesAfter1462302223And2944909171 ∨
      let d := ((certificates.find? fun t => t.1 == p).getD (0, 1)).2
      1 < d ∧ d < p ∧ d ∣ p

set_option maxHeartbeats 4500000 in
private theorem checked_least_prime : ∀ r ∈ coefficients, LeastPrimeCheck r := by
  intro r hr
  simp only [coefficients, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold LeastPrimeCheck <;> decide +kernel

/-- The least simple prime beyond the pair 1462302223, 2944909171
is one of the four candidates required by the balance. -/
theorem least_prime_after_1462302223_and_2944909171 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (h3div : 3 ∣ m / 2) (h20 : m % 20 ≠ 10)
    (hCore : coreAfter1462302223And2944909171 ⊆ P) :
    ∃ p ∈ P, p ∈ nextCandidatesAfter1462302223And2944909171 ∧
      ∀ r ∈ P, r ∉ coreAfter1462302223And2944909171 → p ≤ r := by
  classical
  have hCore152 : coreAfter152450047 ⊆ P := by
    intro p hp
    exact hCore (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
  have h1462 := hCore (by decide : 1462302223 ∈ coreAfter1462302223And2944909171)
  have h2944 := hCore (by decide : 2944909171 ∈ coreAfter1462302223And2944909171)
  have hcut := (next_pair_cutoffs_after_152450047 hP E hCore152 h1462 h2944
    (by decide) (by decide) (by decide)).2.1
  obtain ⟨q, hqS, hq⟩ := exists_next_source_after_1462302223_and_2944909171
    hP E hm4 hm he h3div h20 hCore
  have hqC : q ∉ coreAfter1462302223And2944909171 :=
    (show ∀ q ∈ nextCandidatesAfter1462302223And2944909171, q ∉ coreAfter1462302223And2944909171 by decide) q hqS
  let T := P \ coreAfter1462302223And2944909171
  have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hq, hqC⟩
  have hT : T.Nonempty := ⟨q, hqT⟩
  let p := T.min' hT
  obtain ⟨hp, hpC⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  have hmin : ∀ r ∈ P, r ∉ coreAfter1462302223And2944909171 → p ≤ r :=
    fun r hr hrC => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrC⟩)
  have hhi : p ≤ 46755463687 := (hmin q hq hqC).trans
    ((show ∀ t ∈ nextCandidatesAfter1462302223And2944909171, t ≤ 46755463687 by decide) q hqS)
  have hlo : 13888408228 ≤ p := hcut p hp hpC
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) := fun r hr hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h5no := (setup5 hP hz (by decide) E hm4).2.2.1
  have hEven : 2 ∣ p + 1 := by
    have hOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    omega
  have hF {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) (hd : r ∣ p + 1) :
      r ∈ availableFactors := by
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp hd
    have h2r := twice_prime_le_of_dvd hr hr2 (Nat.succ_pos p) hEven hd
    have hrC : r ∈ coreAfter1462302223And2944909171 := by
      by_contra hn
      have h := hmin r hrP hn
      omega
    by_contra hn
    have hr5 : r ≠ 5 := fun he => h5no p hp (he ▸ hd)
    have hr13 : r ≠ 13 := fun he => three_not_dvd_half_of_supplier_13 hP E hm4 hp (he ▸ hd) h3div
    obtain ⟨s, hs, hrd⟩ := assigned_pair_sources r hrC hn hr5 hr13
    have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp s (hCore hs) hd hrd
    apply hpC
    change p ∈ coreAfter1462302223And2944909171
    rwa [heq]
  have hsmall : ∃ a u, a ∈ ({1,13567} : Finset ℕ) ∧ p + 1 = a * u ∧ ¬ 13567 ∣ u := by
    by_cases hd : 13567 ∣ p + 1
    · obtain ⟨u, hu⟩ := hd
      refine ⟨13567,u, by decide, hu, ?_⟩
      intro hd
      exact F6 13567 (hP _ (hCore (by decide))).1 (by decide) (by decide) p hp
        (hu.symm ▸ Nat.mul_dvd_mul_left 13567 hd)
    · exact ⟨1,p+1, by decide,by simp,hd⟩
  obtain ⟨a,u,ha,hu,hnu⟩ := hsmall
  have ha0 : 0 < a := (show ∀ a ∈ ({1,13567} : Finset ℕ), 0 < a by decide) a ha
  have haOdd : ¬ 2 ∣ a := (show ∀ a ∈ ({1,13567} : Finset ℕ), ¬ 2 ∣ a by decide) a ha
  have huPos : 0 < u := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hu
  have huEven := (Nat.prime_two.dvd_mul.mp (hu ▸ hEven)).resolve_left haOdd
  have huBound : u ≤ 46755463688 := by
    have hu' := Nat.le_mul_of_pos_left u ha0
    omega
  have hUF (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) (hd : r ∣ u) :
      r ∈ availableLargeFactors := by
    have hr135 : r ≠ 13567 := fun he => hnu (he ▸ hd)
    exact (Finset.mem_insert.mp (hF hr hr2 hr53 (hu.symm ▸ hd.mul_left a))).resolve_left hr135
  obtain ⟨i,j,b,hb,hform⟩ := large_factor_shape huPos huEven huBound hUF
  have hbOdd : ¬ 2 ∣ b := (show ∀ b ∈ availableLargeFactors, ¬ 2 ∣ b by decide) b hb
  have hi0 : 0 < i := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero, one_mul] at hform
    rcases Nat.prime_two.dvd_mul.mp (hform ▸ huEven) with hd | hd
    · exact (by decide : ¬ 2 ∣ 53) (Nat.prime_two.dvd_of_dvd_pow hd)
    · exact hbOdd hd
  have hEq : p + 1 = 2 ^ i * 53 ^ j * (a * b) := by
    rw [hu,hform]
    ac_rfl
  have hi2 : 2 ≤ 2 ^ i := Nat.le_self_pow (Nat.ne_of_gt hi0) 2
  have hprod : 2 * (a*b) ≤ p+1 := by
    rw [hEq]
    exact Nat.mul_le_mul_right _ (hi2.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hrC := coefficient_cases a ha b hb (hprod.trans (by omega))
  have hrPos := all_coefficients_positive (a*b) hrC
  have hi : i < 36 := by
    by_contra! hn
    have hab := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have hb := Nat.le_mul_of_pos_right (2 ^ i) (show 0 < 53 ^ j * (a*b) from
      Nat.mul_pos (by positivity) hrPos)
    rw [← Nat.mul_assoc, ← hEq] at hb
    omega
  have hj : j < 7 := by
    by_contra! hn
    have hab := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hn
    have hb := Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i)
    have hc := Nat.le_mul_of_pos_right (2 ^ i * 53 ^ j) hrPos
    rw [← hEq] at hc
    omega
  have hpEq : p = 2 ^ i * 53 ^ j * (a*b) - 1 := by omega
  refine ⟨p,hp,?_,hmin⟩
  rcases checked_least_prime _ hrC ⟨i,hi⟩ ⟨j,hj⟩ hi0 (hpEq ▸ hlo) (hpEq ▸ hhi) with hin | hf
  · exact hpEq.symm ▸ hin
  · exact (Nat.not_prime_of_dvd_of_lt hf.2.2 hf.1 hf.2.1 (hpEq ▸ (hP p hp).1)).elim

end OMA.Erdos1052Z53With421.Branch8191
