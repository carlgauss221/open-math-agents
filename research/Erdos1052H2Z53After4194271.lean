import Erdos1052H2Z53After176383
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)

open private ratio leafExceptions leafTailSharp close_53887_weight_balance from Erdos1052H2Z53With6781

private abbrev core := coreWith4194271Without1048573

/-- The core chains follow the known divisibility relations between simple primes. -/
private def coreChain : ℕ → List ℕ
  | 3 => [3, 5]
  | 5 => [5]
  | 7 => [7, 13, 176383]
  | 13 => [13, 176383]
  | 127 => [127, 430783]
  | 211 => [211, 421, 53887]
  | 421 => [421, 53887]
  | 3391 => [3391, 6781, 216991, 433981, 3471847]
  | 6781 => [6781, 216991, 433981, 3471847]
  | 131071 => [131071, 4194271]
  | 216991 => [216991, 433981, 3471847]
  | 433981 => [433981, 3471847]
  | p => [p]

private def chainWeight (p : ℕ) : ℚ :=
  ((coreChain p).map (fun q => 1 + 1 / (q : ℚ))).prod *
    (if p = 3 ∨ p = 5 then 1 else ratio 1073741824)

private def weight (p : ℕ) : ℚ :=
  if p ∈ core then chainWeight p else
  if p = 31 ∨ p = 8191 then 1 else ratio p

private def openSources : Finset ℕ :=
  {13567, 53887, 176383, 430783, 524287, 1438207, 3471847, 4194271}

private theorem core_weights :
    ∀ p ∈ core, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p := by decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges : ∀ c ∈ core, ∀ p ∈ core, c ∣ p + 1 →
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by decide +kernel

private theorem boundary_weights : ∀ c ∈ openSources,
    (1 + 1 / (c : ℚ)) * ratio 1073741824 ≤ weight c := by decide +kernel

private theorem known_or_open : ∀ c ∈ core,
    c = 5 ∨ c ∈ openSources ∨ ∃ p ∈ core, c ∣ p + 1 := by decide +kernel

private theorem mersenne_weights : ∀ p ∈ mersenneExceptions, 1 ≤ weight p := by decide +kernel
private theorem leaf_weights : ∀ p ∈ leafExceptions, 1 ≤ weight p := by decide +kernel

private theorem weight_product_lt_two :
    (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)) *
       ((∏ p ∈ leafExceptions, weight p) * leafTailSharp)) < 2 := by
  decide +kernel

/-- The enlarged core forces a further simple prime below 2^30. -/
theorem exists_additional_simple_prime_below_2_pow_30 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧ p < 1073741824 := by
  classical
  by_contra hn
  have hfar : ∀ p ∈ P, p ∉ core → 1073741824 ≤ p :=
    fun p hp hnc => not_lt.mp fun h => hn ⟨p, hp, hnc, h⟩
  have hCore : core ⊆ P :=
    Finset.insert_subset
      (mem_4194271_of_no_1048573 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
      (Finset.insert_subset
        (mem_3471847_of_no_1048573 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
        (core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573))
  have hMissing : ∀ p ∈ P, ¬ (p = 31 ∨ p = 8191) := by
    intro p hp
    rintro (rfl | rfl)
    · exact (by decide : ¬ 1073741824 ≤ 31) (hfar 31 hp (by decide))
    · exact (by decide : ¬ 1073741824 ≤ 8191) (hfar 8191 hp (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p := by
    intro p hp
    by_cases hc : p ∈ core
    · exact core_weights p hc
    · rw [weight, if_neg hc, if_neg (hMissing p hp)]
      exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (hP p hp).1.two_le,
        le_rfl⟩
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hWeightStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd _ hne
    by_cases hcC : c ∈ core
    · by_cases hpC : p ∈ core
      · exact core_edges c hcC p hpC hd
      rcases known_or_open c hcC with rfl | hOpen | ⟨q, hqC, hqd⟩
      · exact (h5no p hp hd).elim
      · exact far_step (N := 1073741824) (by decide) (hfar p hp hpC) (hBd p hp).2
          (boundary_weights c hOpen)
      · have heq := F3 c (hP c hc).1 (hP c hc).2
          (Finset.notMem_singleton.mpr (fun heq => hzP (heq ▸ hc))) p hp q (hCore hqC) hd hqd
        exact (hpC (heq.symm ▸ hqC)).elim
    · exact (hne (by rw [weight, if_neg hcC, if_neg (hMissing c hc)])).elim
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact close_53887_weight_balance hP hK E ((by decide : 39 ≤ 42).trans hm42) he weight
    hBd hWeightStep mersenne_weights leaf_weights weight_product_lt_two

private def cofactorChoice : Fin 9 → ℕ := ![1, 13567, 53887, 176383, 430783, 524287, 1438207, 3471847, 4194271]

private def candidates : Finset ℕ :=
  {16777183, 33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883}

-- Proper divisors for the composite candidates, indexed by the exponent of 2.
private def candidateDivisors (j c : ℕ) : Array ℕ :=
  match j, c with
  | 0, 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 3, 31, 3, 7, 3, 233, 3]
  | 1, 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 163, 3, 29, 3, 7, 3, 11]
  | 2, 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2999, 3, 0, 3, 7, 3]
  | 3, 0 => #[0, 0, 0, 0, 0, 0, 7, 3, 3061, 3, 0, 3, 7]
  | 4, 0 => #[0, 7, 3, 4481, 3, 0, 3, 7]
  | 5, 0 => #[0, 3]
  | 0, 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 5, 3, 331, 3, 5, 3]
  | 1, 1 => #[0, 0, 0, 0, 5, 3, 0, 3, 5, 3, 7]
  | 2, 1 => #[0, 5, 3, 11527, 3]
  | 0, 2 => #[0, 0, 0, 0, 0, 0, 0, 5, 3, 7, 3, 5, 3, 107, 3]
  | 1, 2 => #[0, 0, 1223, 3, 5, 3, 23, 3, 5]
  | 2, 2 => #[0, 5, 3]
  | 0, 3 => #[0, 0, 0, 0, 0, 0, 3, 7, 3, 5, 3, 991, 3]
  | 1, 3 => #[0, 3, 5, 3, 17, 3, 5]
  | 2, 3 => #[0, 41]
  | 0, 4 => #[0, 0, 0, 0, 3, 5, 3, 19, 3, 5, 3, 13]
  | 1, 4 => #[0, 3, 5, 3, 11, 3]
  | 0, 5 => #[0, 0, 0, 0, 3, 0, 3, 5, 3, 7, 3, 5]
  | 1, 5 => #[0, 3, 13, 3, 5, 3]
  | 0, 6 => #[0, 0, 0, 5, 3, 29, 3, 5, 3, 7]
  | 1, 6 => #[0, 3, 0, 3]
  | 0, 7 => #[0, 167, 3, 5, 3, 0, 3, 5, 3]
  | 1, 7 => #[0, 3, 463]
  | 0, 8 => #[0, 7, 3, 0, 3, 229, 3, 7, 3]
  | 1, 8 => #[0, 3, 7]
  | _, _ => #[]

private def checkedCandidate (i : Fin 31) (j : Fin 6) (c : Fin 9) : Bool :=
  let p := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c - 1
  let d := (candidateDivisors j c).getD i 0
  if 0 < (i : ℕ) ∧ 6759549 ≤ p ∧ p < 1073741824 ∧ p ∉ candidates then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedCandidateRow (i : Fin 31) : Bool :=
  (List.finRange 6).all fun j => (List.finRange 9).all fun c => checkedCandidate i j c

set_option maxRecDepth 16384 in
private theorem candidate_rows (i : Fin 31) : checkedCandidateRow i = true := by
  fin_cases i <;> rfl

private theorem checked_cofactors : ∀ D ∈ openSources.powerset,
    ∏ r ∈ D, r ≤ 536870912 → ∃ c : Fin 9, cofactorChoice c = ∏ r ∈ D, r := by decide +kernel

private theorem checked_prime_candidate (i : Fin 31) (j : Fin 6) (c : Fin 9) (hi : 0 < (i : ℕ))
    {p : ℕ} (hshape : 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c = p + 1)
    (hlo : 6759549 ≤ p) (hhi : p < 1073741824) (hp : p.Prime) : p ∈ candidates := by
  by_contra hn
  have hr := candidate_rows i
  simp only [checkedCandidateRow, List.all_eq_true] at hr
  have hc := hr j (by simp) c (by simp)
  have hguard : 0 < (i : ℕ) ∧ 6759549 ≤ p ∧ p < 1073741824 ∧ p ∉ candidates :=
    ⟨hi, hlo, hhi, hn⟩
  simp only [checkedCandidate, hshape, Nat.add_sub_cancel, if_pos hguard, decide_eq_true_eq] at hc
  exact Nat.not_prime_of_dvd_of_lt hc.2.2 hc.1 hc.2.1 hp

private theorem core_bounded : ∀ p ∈ core, p ≤ 4194271 := by decide +kernel

/-- The least simple prime outside the forced core has one of eight values. -/
theorem least_additional_simple_prime_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∃ p ∈ P, p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ coreWith4194271Without1048573 → p ≤ q := by
  classical
  obtain ⟨s, hs, hsCore, hsSmall⟩ := exists_additional_simple_prime_below_2_pow_30
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  let T := P \ core
  have hT : T.Nonempty := ⟨s, Finset.mem_sdiff.mpr ⟨hs, hsCore⟩⟩
  let p := T.min' hT
  have hpT : p ∈ T := T.min'_mem hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp hpT
  have hpMin : ∀ q ∈ P, q ∉ core → p ≤ q :=
    fun q hq hqCore => T.min'_le q (Finset.mem_sdiff.mpr ⟨hq, hqCore⟩)
  have hhi : p < 1073741824 := (hpMin s hs hsCore).trans_lt hsSmall
  have hlo := additional_simple_prime_bound_after_4194271 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 p hp hpCore
  refine ⟨p, hp, hpCore, ?_, hpMin⟩
  change p ∈ candidates
  have hCore : core ⊆ P :=
    Finset.insert_subset
      (mem_4194271_of_no_1048573 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
      (Finset.insert_subset
        (mem_3471847_of_no_1048573 hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
        (core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573))
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 53)
  have hD : D ⊆ openSources := by
    intro r hrD
    obtain ⟨hrF, hr2, hr53⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hrPr, hrDiv, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hrDiv
    have hrBound := Nat.le_of_dvd (Nat.succ_pos p) h2r
    have hrlt : r < p := by clear * - hrBound hlo; omega
    have hrCore : r ∈ core := by
      by_contra hn
      exact (not_le_of_gt hrlt) (hpMin r hrP hn)
    rcases known_or_open r hrCore with rfl | hOpen | ⟨q, hq, hqd⟩
    · exact (h5no p hp hrDiv).elim
    · exact hOpen
    · have heq := F3 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp q (hCore hq) hrDiv hqd
      have hqBound := core_bounded q hq
      clear * - heq hqBound hlo
      omega
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 53 D) := by
    intro r hr
    by_cases hr2 : r = 2
    · simp [hr2]
    by_cases hr53 : r = 53
    · simp [hr53]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨hr, hr2, hr53⟩))))
  have hp0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have heach : ∀ r ∈ D, (p + 1).factorization r = 1 := by
    intro r hrD
    obtain ⟨hrF, hr2, hr53⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hrDiv, _⟩ := Nat.mem_primeFactors.mp hrF
    have hge := (hr.dvd_iff_one_le_factorization hp0).mp hrDiv
    have hlt : (p + 1).factorization r < 2 := by
      by_contra! h
      have hdiv := (hr.pow_dvd_iff_le_factorization hp0).mpr h
      exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp (by simpa only [pow_two] using hdiv)
    clear * - hge hlt
    omega
  have h2D : 2 ∉ insert 53 D := by simp [D]
  have h53D : 53 ∉ D := by simp [D]
  have hprod : ∏ r ∈ D, r ^ (p + 1).factorization r = ∏ r ∈ D, r :=
    Finset.prod_congr rfl (fun r hr => by rw [heach r hr, pow_one])
  have hform :
      2 ^ (p + 1).factorization 2 * 53 ^ (p + 1).factorization 53 * ∏ r ∈ D, r = p + 1 := by
    calc
      _ = ∏ r ∈ insert 2 (insert 53 D), r ^ (p + 1).factorization r := by
        rw [Finset.prod_insert h2D, Finset.prod_insert h53D, ← mul_assoc, hprod]
      _ = ∏ r ∈ (p + 1).primeFactors, r ^ (p + 1).factorization r := by
        symm
        apply Finset.prod_subset hsub
        intro r _ hr
        have hzero : (p + 1).factorization r = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hr
        rw [hzero, pow_zero]
      _ = p + 1 := (Nat.prod_primeFactors_pow_factorization hp0).symm
  have hi1 : 1 ≤ (p + 1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hp0).mp htwo
  have h2i : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hi1
  have h53j : 1 ≤ 53 ^ (p + 1).factorization 53 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : 2 * (∏ r ∈ D, r) ≤ p + 1 := by
    rw [← hform]
    exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul h2i h53j) le_rfl
  have hDsmall : ∏ r ∈ D, r ≤ 536870912 := by clear * - hbound hhi; omega
  obtain ⟨c, hc⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) hDsmall
  have factor_exp_lt {q b : ℕ} (hq : q.Prime) (hb : 1073741824 < q ^ b) :
      (p + 1).factorization q < b := by
    by_contra! h
    have hdv := (hq.pow_dvd_iff_le_factorization hp0).mpr h
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hdv
    clear * - hle hb hhi
    omega
  let i : Fin 31 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 6 := ⟨(p + 1).factorization 53, factor_exp_lt hz (by decide)⟩
  have hshape : 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * cofactorChoice c = p + 1 := by
    simpa only [i, j, hc] using hform
  exact checked_prime_candidate i j c hi1 hshape hlo hhi (hP p hp).1

/-- The least additional odd simple prime divisor of the original integer is one of eight values. -/
theorem large_h2_least_additional_simple_prime_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ coreWith4194271Without1048573 ∧
      p ∈ ({16777183, 33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} :
        Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 →
        q ∉ coreWith4194271Without1048573 → p ≤ q := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 53)
  have dvd_of_mem {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53With421.divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd (by norm_num) (by decide) (by decide) hd6781
  have h53887 := mem_of_dvd (by norm_num) (by decide) (by decide)
    (large_h2_divisor_53887_of_mem_6781 h hS he h4 ha hd3391 hd6781)
  have hePos : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le hePos) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨p, hp, hpCore, hpOptions, hpMin⟩ := least_additional_simple_prime_cases hP hzP E
    h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp))
  have hpSimple : ¬ p ^ 2 ∣ n := by
    intro ht
    exact hzP (((hS p).mp ⟨(hP p hp).1, (hP p hp).2, ht⟩) ▸ hp)
  exact ⟨p, (hP p hp).1, dvd_of_mem hp, hpSimple, hpCore, hpOptions,
    fun _ hq hd hq2 hq53 hqCore => hpMin _ (mem_of_dvd hq hq2 hq53 hd) hqCore⟩

end OMA.Erdos1052Z53With421.Branch6781
