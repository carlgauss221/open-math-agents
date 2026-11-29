import Erdos1052H2Z53After4194271
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one zleaf_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private candidates core_subset prime_candidate_from_core_factors small_leaf_values_through_24
  coreChain contradiction_from_core_weights contradiction_from_core_weights_with_exceptions floorWith304899883
  known_suppliers_in_P openSources remote_source_lower_bound weightFor weightProductForExceptions
  additional_prime_cutoff_outside_candidates fiveLargestCandidates no_small_supplier_of_five_largest_candidates
  chainWithFiveLargestCandidates chainWithSixLargestCandidates no_small_supplier_of_46019263 known_or_open
  from Erdos1052H2Z53After4194271
open private ratio leafExceptions shifted_fiber_bound
  small_leaf_values_2 small_leaf_values_3 small_leaf_values_4 from Erdos1052H2Z53With6781

private abbrev core := coreWith4194271Without1048573
private abbrev enlargedCore := insert 16777183 core

/-- The second additional simple prime is either one of seven given values or at least 2^30. -/
theorem second_additional_simple_prime_cases_after_16777183 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hpCore : p ∉ enlargedCore)
    (hmin : ∀ q ∈ P, q ∉ enlargedCore → p ≤ q) :
    p ∈ ({33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} : Finset ℕ) ∨
      1073741824 ≤ p := by
  by_cases hlarge : 1073741824 ≤ p
  · exact Or.inr hlarge
  left
  have hsmall := Nat.lt_of_not_ge hlarge
  have hCore := core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hpBeyond : p ∉ core := fun h => hpCore (Finset.mem_insert_of_mem h)
  have hlo := additional_simple_prime_bound_after_4194271 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 p hp hpBeyond
  have hpNe : p ≠ 16777183 := fun h => hpCore (h ▸ Finset.mem_insert_self 16777183 core)
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have hpCandidate := prime_candidate_from_core_factors hP E hm4 hCore hp hlo hsmall (by
    intro r hrPr hr2 hr53 hrDiv
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrDiv
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hrDiv
    have hrBound := Nat.le_of_dvd (Nat.succ_pos p) h2r
    have hrlt : r < p := by clear * - hrBound hlo; omega
    by_contra hrCore
    have hrBeyond : r ∉ enlargedCore := by
      intro hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rcases supplier_16777183_cases_of_no_1048573 hP hzP E hm4 hm he
          h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hrDiv with heq | heq | hfar
        · clear * - hsmall heq; omega
        · clear * - hsmall heq; omega
        · clear * - hsmall hfar; omega
      · exact hrCore hr
    exact (not_le_of_gt hrlt) (hmin r hrP hrBeyond))
  have hcases : ∀ q ∈ candidates, q ≠ 16777183 →
      q ∈ ({33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} :
        Finset ℕ) := by decide +kernel
  exact hcases p hpCandidate hpNe

/-- Every simple prime additional to the nucleus augmented by 16777183 is at least 33554167. -/
theorem additional_simple_prime_bound_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∀ q ∈ P, q ∉ enlargedCore → 33554167 ≤ q := by
  classical
  intro q hq hqCore
  let T := P \ enlargedCore
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  have hpMin : ∀ r ∈ P, r ∉ enlargedCore → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hlo : 33554167 ≤ p := by
    rcases second_additional_simple_prime_cases_after_16777183 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hpCore hpMin with hNear | hFar
    · exact (by decide +kernel : ∀ r ∈ ({33554167, 46019263, 92045311, 111099103, 152450047,
        252495391, 304899883} : Finset ℕ), 33554167 ≤ r) p hNear
    · exact (by decide : 33554167 ≤ 1073741824).trans hFar
  exact hlo.trans (hpMin q hq hqCore)

private theorem one_sub_sum_le_prod {α : Type*} (S : Finset α) (w : α → ℚ)
    (h0 : ∀ z ∈ S, 0 ≤ w z) (h1 : ∀ z ∈ S, w z ≤ 1) :
    1 - ∑ z ∈ S, w z ≤ ∏ z ∈ S, (1 - w z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hz0 := h0 z (Finset.mem_insert_self _ _)
    have hz1 := h1 z (Finset.mem_insert_self _ _)
    have hT0 : ∀ x ∈ T, 0 ≤ w x := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hT1 : ∀ x ∈ T, w x ≤ 1 := fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    have hsum : 0 ≤ ∑ x ∈ T, w x := Finset.sum_nonneg hT0
    rw [Finset.sum_insert hz, Finset.prod_insert hz]
    calc
      1 - (w z + ∑ x ∈ T, w x) ≤ (1 - w z) * (1 - ∑ x ∈ T, w x) := by
        nlinarith [mul_nonneg hz0 hsum]
      _ ≤ (1 - w z) * ∏ x ∈ T, (1 - w x) :=
        mul_le_mul_of_nonneg_left (ih hT0 hT1) (sub_nonneg.mpr hz1)

private theorem sum_geometric_quarter_add_remainder (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 4 : ℚ) ^ i) + (4 / 3) * (1 / 4 : ℚ) ^ n = 4 / 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- A fiber whose successive admissible exponents differ by two has a sharper cap. -/
private theorem fourth_power_fiber_bound {A : ℕ} (hA : 3 ≤ A) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∃ j : ℕ, q + 1 = A * 4 ^ j) :
    ∏ q ∈ Q, ratio q ≤ (3 : ℚ) * A / (3 * A - 8) := by
  classical
  let w (q : ℕ) : ℚ := 2 / ((q : ℚ) + 1)
  choose! K hK using hQ
  let I := Q.image K
  have hInj : Set.InjOn K (↑Q : Set ℕ) := by
    intro p hp q hq heq
    apply Nat.succ.inj
    change p + 1 = q + 1
    rw [hK p hp, hK q hq, heq]
  have hAq : (3 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA
  have h0 : ∀ q ∈ Q, 0 ≤ w q := fun q _ => by dsimp [w]; positivity
  have h1 : ∀ q ∈ Q, w q ≤ 1 := by
    intro q hq
    have hq3 : 3 ≤ q + 1 := by
      rw [hK q hq]
      exact hA.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hq3q : (3 : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hq3
    apply (div_le_iff₀ (show 0 < (q : ℚ) + 1 by positivity)).mpr
    linarith
  have hI : I ⊆ Finset.range (I.sup id + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hSum : ∑ q ∈ Q, w q ≤ 8 / (3 * (A : ℚ)) := by
    have hEq : ∑ q ∈ Q, w q = ∑ i ∈ I, (2 / (A : ℚ)) * (1 / 4 : ℚ) ^ i := by
      symm
      dsimp only [I]
      rw [Finset.sum_image hInj]
      apply Finset.sum_congr rfl
      intro q hq
      have hCast : (q : ℚ) + 1 = (A : ℚ) * (4 : ℚ) ^ K q := by exact_mod_cast hK q hq
      dsimp only [w]
      rw [hCast, one_div, inv_pow]
      field_simp
    rw [hEq, ← Finset.mul_sum]
    have hgeom : ∑ i ∈ I, (1 / 4 : ℚ) ^ i ≤ 4 / 3 := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hI
        (fun i _ _ => by positivity : ∀ i ∈ Finset.range (I.sup id + 1), i ∉ I → 0 ≤ (1 / 4 : ℚ) ^ i)
      exact hsum.trans (by
        have h := sum_geometric_quarter_add_remainder (I.sup id + 1)
        have hrem : 0 ≤ (4 / 3 : ℚ) * (1 / 4 : ℚ) ^ (I.sup id + 1) := by positivity
        linarith)
    calc
      _ ≤ (2 / (A : ℚ)) * (4 / 3) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 8 / (3 * (A : ℚ)) := by ring
  have hProd : 1 - 8 / (3 * (A : ℚ)) ≤ ∏ q ∈ Q, (1 - w q) :=
    (sub_le_sub_left hSum 1).trans (one_sub_sum_le_prod Q w h0 h1)
  have hPos : 0 < 1 - 8 / (3 * (A : ℚ)) := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by positivity : 0 < 3 * (A : ℚ))).mpr (by linarith)
  calc
    (∏ q ∈ Q, ratio q) = (∏ q ∈ Q, (1 - w q))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro q _
      dsimp only [ratio, w]
      rw [one_sub_div (by positivity : (q : ℚ) + 1 ≠ 0), inv_div]
      congr 1
      ring
    _ ≤ (1 - 8 / (3 * (A : ℚ)))⁻¹ := inv_anti₀ hPos hProd
    _ = 3 * (A : ℚ) / (3 * (A : ℚ) - 8) := by
      rw [one_sub_div (by positivity : 3 * (A : ℚ) ≠ 0), inv_div]

private theorem prime_leaf_exponents_odd {p k j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hshape : p + 1 = 2 ^ k * 53 ^ j) : (k + j) % 2 = 1 := by
  by_contra hn
  have hEven : Even (k + j) := Nat.even_iff.mpr (by omega)
  have hcast := congrArg (fun q : ℕ => (q : ZMod 3)) hshape
  push_cast at hcast
  change (p : ZMod 3) + 1 = (2 : ZMod 3) ^ k * (53 : ZMod 3) ^ j at hcast
  rw [show (2 : ZMod 3) = -1 by decide, show (53 : ZMod 3) = -1 by decide,
    ← pow_add, hEven.neg_one_pow] at hcast
  have hp0 : (p : ZMod 3) = 0 := add_right_cancel (hcast.trans (zero_add (1 : ZMod 3)).symm)
  have hpLarge : 3 < p := by
    have h53 : 53 ≤ 53 ^ j := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 53) hj
    have hprod := h53.trans (Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ k))
    rw [← hshape] at hprod
    clear * - hprod
    omega
  exact Nat.not_prime_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff p 3).mp hp0) (by decide) hpLarge hp

private def parityFiberFactor (j s : ℕ) : ℚ :=
  3 * ((2 ^ (s + 1) * 53 ^ j : ℕ) : ℚ) / (3 * ((2 ^ (s + 1) * 53 ^ j : ℕ) : ℚ) - 8)

private theorem parity_fiber_factor_nonneg {j s : ℕ} (hpos : 3 ≤ 2 ^ (s + 1) * 53 ^ j) :
    0 ≤ parityFiberFactor j s := by
  have h : (3 : ℚ) ≤ ((2 ^ (s + 1) * 53 ^ j : ℕ) : ℚ) := by exact_mod_cast hpos
  unfold parityFiberFactor
  exact div_nonneg (by positivity) (by linarith)

private def leafTailForParity (s₂ s₃ s₄ : ℕ) : ℚ :=
  (889192448 / 889192446) * (parityFiberFactor 2 s₂ *
    (parityFiberFactor 3 s₃ * (parityFiberFactor 4 s₄ * (53 ^ 5 / (53 ^ 5 - 3)))))

private abbrev leafTailWithParity := leafTailForParity 14 9 4

private theorem leaf_tail_parity_bound_from_small_values {R exceptions : Finset ℕ}
    {s₂ s₃ s₄ : ℕ} (hBase : leafExceptions ⊆ exceptions)
    (hSmall₂ : ∀ k : ℕ, 1 ≤ k → k ≤ s₂ → (2 ^ k * 53 ^ 2 - 1).Prime →
      2 ^ k * 53 ^ 2 - 1 ∈ exceptions)
    (hSmall₃ : ∀ k : ℕ, 1 ≤ k → k ≤ s₃ → (2 ^ k * 53 ^ 3 - 1).Prime →
      2 ^ k * 53 ^ 3 - 1 ∈ exceptions)
    (hSmall₄ : ∀ k : ℕ, 1 ≤ k → k ≤ s₄ → (2 ^ k * 53 ^ 4 - 1).Prime →
      2 ^ k * 53 ^ 4 - 1 ∈ exceptions)
    (hOdd₂ : (s₂ + 1 + 2) % 2 = 1) (hOdd₃ : (s₃ + 1 + 3) % 2 = 1)
    (hOdd₄ : (s₄ + 1 + 4) % 2 = 1)
    (hPos₂ : 3 ≤ 2 ^ (s₂ + 1) * 53 ^ 2) (hPos₃ : 3 ≤ 2 ^ (s₃ + 1) * 53 ^ 3)
    (hPos₄ : 3 ≤ 2 ^ (s₄ + 1) * 53 ^ 4)
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ exceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailForParity s₂ s₃ s₄ := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 5
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hFrom {j s : ℕ} (hj : j < 5)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ exceptions) :
      ∀ x ∈ D j, ∃ k, s < k ∧ x + 1 = 2 ^ k * 53 ^ j := by
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 5 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 53 ^ j - 1 := by clear * - he; omega
    exact hRex x hxR (hx'.symm ▸ hsmall (K x) hk hk' (hx' ▸ hRp x hxR))
  have hParity {j s : ℕ} (hj1 : 1 ≤ j) (hj : j < 5)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ exceptions)
      (hOdd : (s + 1 + j) % 2 = 1) (hpos : 3 ≤ 2 ^ (s + 1) * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ parityFiberFactor j s := by
    apply fourth_power_fiber_bound hpos
    intro x hx
    obtain ⟨k, hk, he⟩ := hFrom hj hsmall x hx
    have hp := hRp x (Finset.mem_filter.mp hx).1
    have hX := prime_leaf_exponents_odd hp hj1 he
    let u := (k - (s + 1)) / 2
    have hkShape : k = s + 1 + 2 * u := by
      dsimp [u]
      clear * - hk hOdd hX
      omega
    refine ⟨u, ?_⟩
    calc
      x + 1 = 2 ^ k * 53 ^ j := he
      _ = (2 ^ (s + 1) * 53 ^ j) * 4 ^ u := by
        rw [hkShape, pow_add, pow_mul]
        norm_num; ac_rfl
  have h1 := shifted_fiber_bound (s := 24) (u := 53) (R := D 1) (by decide)
    (by
      simpa using (hFrom (j := 1) (s := 24) (by decide)
        (fun _ hk hle hp => hBase (small_leaf_values_through_24 hk hle hp))))
  have h2 := hParity (j := 2) (s := s₂) (by decide) (by decide) hSmall₂ hOdd₂ hPos₂
  have h3 := hParity (j := 3) (s := s₃) (by decide) (by decide) hSmall₃ hOdd₃ hPos₃
  have h4 := hParity (j := 4) (s := s₄) (by decide) (by decide) hSmall₄ hOdd₄ hPos₄
  have h5 : ∏ x ∈ D 5, ratio x ≤ (53 : ℚ) ^ 5 / ((53 : ℚ) ^ 5 - 3) := by
    apply zleaf_bound (z := 53) (by decide) 5 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 5 = 5 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h5
  have h45 := mul_le_mul h4 h5 (hn 5) (parity_fiber_factor_nonneg hPos₄)
  have h345 := mul_le_mul h3 h45 (mul_nonneg (hn 4) (hn 5)) (parity_fiber_factor_nonneg hPos₃)
  have h2345 := mul_le_mul h2 h345 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (hn 5)))
    (parity_fiber_factor_nonneg hPos₂)
  have h := mul_le_mul h1 h2345
    (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (hn 5)))) (by norm_num)
  norm_num [leafTailForParity] at h ⊢
  exact h

/-- In fibers 2, 3 and 4 the possible exponents of 2 progress by two, by reduction modulo 3. -/
private theorem leaf_tail_parity_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailWithParity :=
  leaf_tail_parity_bound_from_small_values (s₂ := 14) (s₃ := 9) (s₄ := 4)
    (fun _ h => h) (fun _ => small_leaf_values_2) (fun _ => small_leaf_values_3)
    (fun _ => small_leaf_values_4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hRp hRex hform

private def extendedLeafExceptions : Finset ℕ := insert 92045311 (insert 152450047 (insert 252495391 leafExceptions))

private theorem leaf_base_subset_extended : leafExceptions ⊆ extendedLeafExceptions := by decide +kernel

private abbrev leafTailWithExtendedExceptions := leafTailForParity 18 13 8

private theorem small_leaf_values_extended_2 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 18)
    (hp : (2 ^ k * 53 ^ 2 - 1).Prime) : 2 ^ k * 53 ^ 2 - 1 ∈ extendedLeafExceptions := by
  by_cases hl : k ≤ 14
  · exact leaf_base_subset_extended (small_leaf_values_2 hk hl hp)
  have hPos : 1 ≤ 2 ^ k * 53 ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hOdd := prime_leaf_exponents_odd hp (by decide : 1 ≤ 2) (Nat.sub_add_cancel hPos)
  rcases (show k = 15 ∨ k = 17 by clear * - hks hl hOdd; omega) with rfl | rfl
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 368181247) (by decide) (by decide) hp).elim

private theorem small_leaf_values_extended_3 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 13)
    (hp : (2 ^ k * 53 ^ 3 - 1).Prime) : 2 ^ k * 53 ^ 3 - 1 ∈ extendedLeafExceptions := by
  by_cases hl : k ≤ 9
  · exact leaf_base_subset_extended (small_leaf_values_3 hk hl hp)
  have hPos : 1 ≤ 2 ^ k * 53 ^ 3 := Nat.succ_le_of_lt (by positivity)
  have hOdd := prime_leaf_exponents_odd hp (by decide : 1 ≤ 3) (Nat.sub_add_cancel hPos)
  rcases (show k = 10 ∨ k = 12 by clear * - hks hl hOdd; omega) with rfl | rfl
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 609800191) (by decide) (by decide) hp).elim

private theorem small_leaf_values_extended_4 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 8)
    (hp : (2 ^ k * 53 ^ 4 - 1).Prime) : 2 ^ k * 53 ^ 4 - 1 ∈ extendedLeafExceptions := by
  by_cases hl : k ≤ 4
  · exact leaf_base_subset_extended (small_leaf_values_4 hk hl hp)
  have hPos : 1 ≤ 2 ^ k * 53 ^ 4 := Nat.succ_le_of_lt (by positivity)
  have hOdd := prime_leaf_exponents_odd hp (by decide : 1 ≤ 4) (Nat.sub_add_cancel hPos)
  rcases (show k = 5 ∨ k = 7 by clear * - hks hl hOdd; omega) with rfl | rfl
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1009981567) (by decide) (by decide) hp).elim

/-- The three smallest leaves in fibers 2, 3 and 4 are now explicit exceptions. -/
private theorem leaf_tail_parity_bound_with_extended_exceptions {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ extendedLeafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailWithExtendedExceptions :=
  leaf_tail_parity_bound_from_small_values (s₂ := 18) (s₃ := 13) (s₄ := 8)
    leaf_base_subset_extended (fun _ => small_leaf_values_extended_2)
    (fun _ => small_leaf_values_extended_3) (fun _ => small_leaf_values_extended_4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hRp hRex hform

private def chainAfter16777183 (p : ℕ) : List ℕ :=
  if p = 524287 then [524287, 16777183] else coreChain p

private def floorAfter16777183 (p : ℕ) : ℕ :=
  if p = 16777183 then 14227051183 else if p = 4194271 then 113807349313 else
  if p = 3471847 then 94205096497 else if p = 1438207 then 39024308737 else
    floorWith304899883 p

private def weightAfter16777183 : ℕ → ℚ :=
  weightFor enlargedCore chainAfter16777183 floorAfter16777183

private def openSourcesAfter16777183 : Finset ℕ :=
  insert 16777183 (openSources.erase 524287)

private theorem core_weights_after_16777183 :
    ∀ p ∈ enlargedCore,
      1 + 1 / (p : ℚ) ≤ weightAfter16777183 p ∧ weightAfter16777183 p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem core_edges_after_16777183 : ∀ c ∈ enlargedCore, ∀ p ∈ enlargedCore,
    c ∣ p + 1 → (1 + 1 / (c : ℚ)) * weightAfter16777183 p ≤ weightAfter16777183 c := by
  decide +kernel

private theorem boundary_weights_after_16777183 : ∀ c ∈ openSourcesAfter16777183,
    (1 + 1 / (c : ℚ)) * ratio (floorAfter16777183 c) ≤ weightAfter16777183 c := by
  decide +kernel

private theorem known_or_open_after_16777183 : ∀ c ∈ enlargedCore,
    c = 5 ∨ c ∈ openSourcesAfter16777183 ∨ ∃ p ∈ enlargedCore, c ∣ p + 1 := by
  decide +kernel

/-- With 16777183 in the core, the parity-refined balance forces a further simple prime below 2^30. -/
theorem exists_second_additional_simple_prime_below_2_pow_30_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) :
    ∃ p ∈ P, p ∉ enlargedCore ∧ p < 1073741824 := by
  by_contra hn
  have hfar : ∀ p ∈ P, p ∉ enlargedCore → 1073741824 ≤ p :=
    fun p hp hnc => not_lt.mp (fun hl => hn ⟨p, hp, hnc, hl⟩)
  have hCore := core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hFull : enlargedCore ⊆ P := Finset.insert_subset h16777183 hCore
  have hAbsent {p : ℕ} (hlt : p < 1073741824) (hOut : p ∉ enlargedCore) : p ∉ P :=
    fun hp => (not_le_of_gt hlt) (hfar p hp hOut)
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  have hFloor : ∀ c ∈ openSourcesAfter16777183, ∀ p ∈ P, p ∉ enlargedCore →
      c ∣ p + 1 → floorAfter16777183 c ≤ p := by
    intro c _ p hp hpOut hd
    by_cases h167 : c = 16777183
    · subst c
      change 14227051183 ≤ p
      rcases supplier_16777183_cases_of_no_1048573 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | rfl | hLarge
      · rfl
      · decide
      · exact (by decide : 14227051183 ≤ 455232083521).trans hLarge
    by_cases h419 : c = 4194271
    · subst c
      rcases supplier_4194271_cases_of_no_1048573 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hLarge
      · exact (hAbsent (by decide : 33554167 < 1073741824) (by decide) hp).elim
      · exact hLarge
    by_cases h347 : c = 3471847
    · subst c
      rcases supplier_3471847_cases_of_no_1048573 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hLarge
      · exact (hAbsent (by decide : 111099103 < 1073741824) (by decide) hp).elim
      · exact hLarge
    by_cases h143 : c = 1438207
    · subst c
      rcases supplier_1438207_cases_of_no_1048573 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hLarge
      · exact (hAbsent (by decide : 304899883 < 1073741824) (by decide) hp).elim
      · exact hLarge
    simpa only [floorAfter16777183, if_neg h167, if_neg h419, if_neg h347, if_neg h143] using
      remote_source_lower_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
        hCore hp hd (hfar p hp hpOut)
  exact contradiction_from_core_weights (O := openSourcesAfter16777183)
    (chain := chainAfter16777183) (sourceFloor := floorAfter16777183)
    hP hzP E hm4 ((by decide : 39 ≤ 42).trans hm42) he
    hfar (by decide) (by decide) (by decide +kernel) hFloor
    core_weights_after_16777183 core_edges_after_16777183 boundary_weights_after_16777183
    (known_suppliers_in_P hFull known_or_open_after_16777183)
    (by decide +kernel) (by decide +kernel)
    (Or.inr ⟨leafTailWithParity, by decide +kernel, fun _ => leaf_tail_parity_bound, by decide +kernel⟩)

/-- The second additional simple prime is one of seven explicit values. -/
theorem second_additional_simple_prime_seven_cases_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) :
    ∃ p ∈ P, p ∉ enlargedCore ∧
      p ∈ ({33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} :
        Finset ℕ) ∧ ∀ q ∈ P, q ∉ enlargedCore → p ≤ q := by
  classical
  obtain ⟨q, hq, hqCore, hqLt⟩ := exists_second_additional_simple_prime_below_2_pow_30_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  let T := P \ enlargedCore
  have hT : T.Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqCore⟩⟩
  let p := T.min' hT
  obtain ⟨hp, hpCore⟩ := Finset.mem_sdiff.mp (T.min'_mem hT)
  have hpMin : ∀ r ∈ P, r ∉ enlargedCore → p ≤ r :=
    fun r hr hrCore => T.min'_le r (Finset.mem_sdiff.mpr ⟨hr, hrCore⟩)
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  have hCases := (second_additional_simple_prime_cases_after_16777183 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hpCore hpMin).resolve_right
    (not_le_of_gt hpLt)
  exact ⟨p, hp, hpCore, hCases, hpMin⟩

private def supplierDivisors111099103 : Array ℕ :=
  #[0, 0, 5, 0, 3, 0, 0, 0, 1291, 0, 3, 0, 0, 0, 59, 0, 3, 0, 0, 0]

private theorem supplier_111099103_ge_2147483648 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hp : p ∈ P) (hd : 111099103 ∣ p + 1) :
    2147483648 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkPos : 0 < k := by clear * - hk; omega
  have hkLt : k < 20 := by clear * - hk hsmall; omega
  have hOdd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hTwo : 2 ∣ p + 1 := by clear * - hOdd; omega
  have hEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ hTwo)).resolve_left (by decide)
  obtain ⟨_, _, _, hThree⟩ := setup5 hP (by norm_num : Nat.Prime 53) (by decide) E hm4
  have hkThree : ¬ 3 ∣ k := by
    intro h
    have hp5 := hThree p hp (hk.symm ▸ h.mul_left 111099103)
    clear * - hp5 hk hkPos
    omega
  have htable : ∀ t : Fin 20, 0 < (t : ℕ) → 2 ∣ (t : ℕ) → (¬ 3 ∣ (t : ℕ)) →
      let n := 111099103 * (t : ℕ) - 1
      let d := supplierDivisors111099103.getD t 0
      1 < d ∧ d < n ∧ d ∣ n := by decide +kernel
  have h := htable ⟨k, hkLt⟩ hkPos hEven hkThree
  have hpEq : p = 111099103 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  exact Nat.not_prime_of_dvd_of_lt h.2.2 h.1 h.2.1 (hpEq ▸ (hP p hp).1)

private def secondCandidatesAbove92045311 : Finset ℕ := insert 16777183 fiveLargestCandidates
private abbrev coreWithSecondCandidates := core ∪ secondCandidatesAbove92045311
private def openSourcesWithSecondCandidates : Finset ℕ := openSources ∪ secondCandidatesAbove92045311

private def chainWithSecondCandidates (p : ℕ) : List ℕ :=
  if p = 524287 then [524287, 16777183] else chainWithFiveLargestCandidates p

private def floorWithSecondCandidates (p : ℕ) : ℕ :=
  if p = 111099103 then 2147483648 else
  if p = 3471847 ∨ p = 1438207 then 1073741824 else floorAfter16777183 p

private def weightWithSecondCandidates : ℕ → ℚ :=
  weightFor coreWithSecondCandidates chainWithSecondCandidates floorWithSecondCandidates

private theorem core_weights_with_second_candidates :
    ∀ p ∈ coreWithSecondCandidates,
      1 + 1 / (p : ℚ) ≤ weightWithSecondCandidates p ∧ weightWithSecondCandidates p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem core_edges_with_second_candidates : ∀ c ∈ coreWithSecondCandidates,
    ∀ p ∈ coreWithSecondCandidates, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightWithSecondCandidates p ≤ weightWithSecondCandidates c := by
  decide +kernel

private theorem boundary_weights_with_second_candidates : ∀ c ∈ openSourcesWithSecondCandidates,
    (1 + 1 / (c : ℚ)) * ratio (floorWithSecondCandidates c) ≤ weightWithSecondCandidates c := by
  decide +kernel

private theorem known_or_open_with_second_candidates {P : Finset ℕ} (hCore : core ⊆ P)
    (h16777183 : 16777183 ∈ P) :
    ∀ c ∈ coreWithSecondCandidates,
      c = 5 ∨ c ∈ openSourcesWithSecondCandidates ∨ ∃ p ∈ coreWithSecondCandidates, p ∈ P ∧ c ∣ p + 1 := by
  intro c hc
  by_cases h524287 : c = 524287
  · subst c
    exact Or.inr (Or.inr ⟨16777183, by decide, h16777183, by decide⟩)
  rcases Finset.mem_union.mp hc with hc | hc
  · rcases known_or_open c hc with h5 | hOpen | ⟨q, hq, hd⟩
    · exact Or.inl h5
    · exact Or.inr (Or.inl (Finset.mem_union_left _ hOpen))
    · exact Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hCore hq, hd⟩)
  · exact Or.inr (Or.inl (Finset.mem_union_right _ hc))

private theorem supplier_16777183_ge_14227051183 {p : ℕ} {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hp : p ∈ P) (hd : 16777183 ∣ p + 1) : 14227051183 ≤ p := by
  rcases supplier_16777183_cases_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | rfl | hLarge
  · rfl
  · decide
  · exact (by decide : 14227051183 ≤ 455232083521).trans hLarge

private theorem source_floor_with_second_candidates {c p : ℕ} {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hCore : core ⊆ P) (hAbsence : 33554167 ∉ P)
    (hp : p ∈ P) (hFar : 1073741824 ≤ p) (hd : c ∣ p + 1) :
    floorWithSecondCandidates c ≤ p := by
  by_cases hc111 : c = 111099103
  · subst c
    exact supplier_111099103_ge_2147483648 hP E hm4 hp hd
  by_cases hcSmall : c = 3471847 ∨ c = 1438207
  · simpa only [floorWithSecondCandidates, if_neg hc111, if_pos hcSmall] using hFar
  rw [floorWithSecondCandidates, if_neg hc111, if_neg hcSmall]
  by_cases hc167 : c = 16777183
  · subst c
    exact supplier_16777183_ge_14227051183 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd
  by_cases hc419 : c = 4194271
  · subst c
    rcases supplier_4194271_cases_of_no_1048573 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hLarge
    · exact (hAbsence hp).elim
    · exact hLarge
  simpa only [floorAfter16777183, if_neg hc167, if_neg hc419,
    if_neg (fun h => hcSmall (Or.inl h)), if_neg (fun h => hcSmall (Or.inr h))] using
    remote_source_lower_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
      hCore hp hd hFar

/-- After 16777183 there is another simple prime below 92045311. -/
theorem exists_second_additional_simple_prime_below_92045311_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) :
    ∃ p ∈ P, p ∉ enlargedCore ∧ p < 92045311 := by
  by_contra hn
  have hmin : ∀ p ∈ P, p ∉ enlargedCore → 92045311 ≤ p :=
    fun p hp hOut => not_lt.mp fun h => hn ⟨p, hp, hOut, h⟩
  have hCore := core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h167Floor {p : ℕ} (hp : p ∈ P) (hd : 16777183 ∣ p + 1) : 14227051183 ≤ p :=
    supplier_16777183_ge_14227051183 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd
  have hfar : ∀ p ∈ P, p ∉ coreWithSecondCandidates → 1073741824 ≤ p := by
    refine additional_prime_cutoff_outside_candidates (S := secondCandidatesAbove92045311)
      hP E hm4 hCore (by decide : 6759549 ≤ 92045311) (by decide +kernel) ?_ ?_
    · intro r hr p hp hpPrime hp2 hpLt hd
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (not_le_of_gt hpLt) ((by decide : 1073741824 ≤ 14227051183).trans (h167Floor hp hd))
      · exact no_small_supplier_of_five_largest_candidates r hr p hpPrime hp2 hpLt hd
    · intro p hp hOut
      apply hmin p hp
      intro hin
      rcases Finset.mem_insert.mp hin with rfl | hc
      · exact hOut (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      · exact hOut (Finset.mem_union_left _ hc)
  have hAbsent33554167 : 33554167 ∉ P :=
    fun hp => (by decide : ¬ 92045311 ≤ 33554167) (hmin _ hp (by decide))
  have hFloor : ∀ c ∈ openSourcesWithSecondCandidates, ∀ p ∈ P, p ∉ coreWithSecondCandidates →
      c ∣ p + 1 → floorWithSecondCandidates c ≤ p :=
    fun _ _ p hp hpOut hd => source_floor_with_second_candidates hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573
      hCore hAbsent33554167 hp (hfar p hp hpOut) hd
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact contradiction_from_core_weights (O := openSourcesWithSecondCandidates)
    (chain := chainWithSecondCandidates) (sourceFloor := floorWithSecondCandidates)
    hP hzP E hm4 ((by decide : 39 ≤ 42).trans hm42) he
    hfar (by decide) (by decide) (by decide +kernel) hFloor
    core_weights_with_second_candidates core_edges_with_second_candidates boundary_weights_with_second_candidates
    (known_or_open_with_second_candidates hCore h16777183) (by decide +kernel) (by decide +kernel)
    (Or.inr ⟨leafTailWithParity, by decide +kernel, fun _ => leaf_tail_parity_bound, by decide +kernel⟩)

/-- After 16777183, the second additional simple prime is 33554167 or 46019263. -/
theorem second_additional_simple_prime_two_cases_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) :
    ∃ p ∈ P, p ∉ enlargedCore ∧ p ∈ ({33554167, 46019263} : Finset ℕ) ∧
      ∀ q ∈ P, q ∉ enlargedCore → p ≤ q := by
  obtain ⟨p, hp, hpCore, hpCases, hpMin⟩ := second_additional_simple_prime_seven_cases_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  obtain ⟨q, hq, hqCore, hqLt⟩ := exists_second_additional_simple_prime_below_92045311_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  have hPrune : ∀ r ∈ ({33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} :
      Finset ℕ), r < 92045311 → r ∈ ({33554167, 46019263} : Finset ℕ) := by decide +kernel
  exact ⟨p, hp, hpCore, hPrune p hpCases hpLt, hpMin⟩

private def secondCandidatesAbove46019263 : Finset ℕ := insert 46019263 secondCandidatesAbove92045311
private abbrev coreWithSecondCandidatesAbove46019263 := core ∪ secondCandidatesAbove46019263
private def openSourcesWithSecondCandidatesAbove46019263 : Finset ℕ := openSources ∪ secondCandidatesAbove46019263

private def chainWithSecondCandidatesAbove46019263 (p : ℕ) : List ℕ :=
  if p = 524287 then [524287, 16777183] else chainWithSixLargestCandidates p

private def weightWithSecondCandidatesAbove46019263 : ℕ → ℚ :=
  weightFor coreWithSecondCandidatesAbove46019263 chainWithSecondCandidatesAbove46019263 floorWithSecondCandidates

private theorem core_weights_with_second_candidates_above_46019263 :
    ∀ p ∈ coreWithSecondCandidatesAbove46019263,
      1 + 1 / (p : ℚ) ≤ weightWithSecondCandidatesAbove46019263 p ∧ weightWithSecondCandidatesAbove46019263 p ≤ ratio p := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem core_edges_with_second_candidates_above_46019263 : ∀ c ∈ coreWithSecondCandidatesAbove46019263,
    ∀ p ∈ coreWithSecondCandidatesAbove46019263, c ∣ p + 1 →
      (1 + 1 / (c : ℚ)) * weightWithSecondCandidatesAbove46019263 p ≤ weightWithSecondCandidatesAbove46019263 c := by
  decide +kernel

private theorem boundary_weights_with_second_candidates_above_46019263 : ∀ c ∈ openSourcesWithSecondCandidatesAbove46019263,
    (1 + 1 / (c : ℚ)) * ratio (floorWithSecondCandidates c) ≤ weightWithSecondCandidatesAbove46019263 c := by
  decide +kernel

private theorem known_or_open_with_second_candidates_above_46019263 {P : Finset ℕ} (hCore : core ⊆ P)
    (h16777183 : 16777183 ∈ P) :
    ∀ c ∈ coreWithSecondCandidatesAbove46019263,
      c = 5 ∨ c ∈ openSourcesWithSecondCandidatesAbove46019263 ∨ ∃ p ∈ coreWithSecondCandidatesAbove46019263, p ∈ P ∧ c ∣ p + 1 := by
  intro c hc
  by_cases h524287 : c = 524287
  · subst c
    exact Or.inr (Or.inr ⟨16777183, by decide, h16777183, by decide⟩)
  rcases Finset.mem_union.mp hc with hc | hc
  · rcases known_or_open c hc with h5 | hOpen | ⟨q, hq, hd⟩
    · exact Or.inl h5
    · exact Or.inr (Or.inl (Finset.mem_union_left _ hOpen))
    · exact Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hCore hq, hd⟩)
  · exact Or.inr (Or.inl (Finset.mem_union_right _ hc))

/-- After 16777183 there is another simple prime below 46019263. -/
theorem exists_second_additional_simple_prime_below_46019263_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) :
    ∃ p ∈ P, p ∉ enlargedCore ∧ p < 46019263 := by
  by_contra hn
  have hmin : ∀ p ∈ P, p ∉ enlargedCore → 46019263 ≤ p :=
    fun p hp hOut => not_lt.mp fun h => hn ⟨p, hp, hOut, h⟩
  have hCore := core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h167Floor {p : ℕ} (hp : p ∈ P) (hd : 16777183 ∣ p + 1) : 14227051183 ≤ p :=
    supplier_16777183_ge_14227051183 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (by norm_num : Nat.Prime 53) (by decide) E hm4
  have hfar : ∀ p ∈ P, p ∉ coreWithSecondCandidatesAbove46019263 → 1073741824 ≤ p := by
    refine additional_prime_cutoff_outside_candidates (S := secondCandidatesAbove46019263)
      hP E hm4 hCore (by decide : 6759549 ≤ 46019263) (by decide +kernel) ?_ ?_
    · intro r hr p hp hpPrime hp2 hpLt hd
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact no_small_supplier_of_46019263 hpPrime hp2 hpLt (h5no p hp) hd
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (not_le_of_gt hpLt) ((by decide : 1073741824 ≤ 14227051183).trans (h167Floor hp hd))
      · exact no_small_supplier_of_five_largest_candidates r hr p hpPrime hp2 hpLt hd
    · intro p hp hOut
      apply hmin p hp
      intro hin
      rcases Finset.mem_insert.mp hin with rfl | hc
      · exact hOut (Finset.mem_union_right _ (by decide : 16777183 ∈ secondCandidatesAbove46019263))
      · exact hOut (Finset.mem_union_left _ hc)
  have hAbsent33554167 : 33554167 ∉ P :=
    fun hp => (by decide : ¬ 46019263 ≤ 33554167) (hmin _ hp (by decide))
  have hFloor : ∀ c ∈ openSourcesWithSecondCandidatesAbove46019263, ∀ p ∈ P, p ∉ coreWithSecondCandidatesAbove46019263 →
      c ∣ p + 1 → floorWithSecondCandidates c ≤ p :=
    fun _ _ p hp hpOut hd => source_floor_with_second_candidates hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573
      hCore hAbsent33554167 hp (hfar p hp hpOut) hd
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm
    ((by decide : 4 ≤ 32).trans he) h127 h421 h3391 h6781 h53887
  exact contradiction_from_core_weights_with_exceptions (O := openSourcesWithSecondCandidatesAbove46019263)
    (chain := chainWithSecondCandidatesAbove46019263) (sourceFloor := floorWithSecondCandidates)
    hP hzP E hm4 ((by decide : 39 ≤ 42).trans hm42) he
    hfar (by decide) (by decide) (by decide +kernel) hFloor
    core_weights_with_second_candidates_above_46019263 core_edges_with_second_candidates_above_46019263 boundary_weights_with_second_candidates_above_46019263
    (known_or_open_with_second_candidates_above_46019263 hCore h16777183) (by decide +kernel) (by decide +kernel)
    (Or.inr ⟨extendedLeafExceptions, leafTailWithExtendedExceptions,
      by decide +kernel, fun _ => leaf_tail_parity_bound_with_extended_exceptions,
      by decide +kernel, by decide +kernel⟩)

/-- After 16777183, the second additional simple prime is exactly 33554167. -/
theorem second_additional_simple_prime_eq_33554167_after_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (h16777183 : 16777183 ∈ P) :
    ∃ p ∈ P, p ∉ enlargedCore ∧ p = 33554167 ∧
      ∀ q ∈ P, q ∉ enlargedCore → p ≤ q := by
  obtain ⟨p, hp, hpCore, hpCases, hpMin⟩ := second_additional_simple_prime_two_cases_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  obtain ⟨q, hq, hqCore, hqLt⟩ := exists_second_additional_simple_prime_below_46019263_after_16777183
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h53887 hn107773 hn1048573 h16777183
  have hpLt := (hpMin q hq hqCore).trans_lt hqLt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpCases
  exact ⟨p, hp, hpCore, hpCases.resolve_right (fun h => (lt_irrefl _ : ¬ 46019263 < 46019263) (h ▸ hpLt)),
    hpMin⟩

/-- The second additional simple prime divisor of the original integer is 33554167. -/
theorem large_h2_second_additional_simple_prime_eq_33554167_after_16777183 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) (hd16777183 : 16777183 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ insert 16777183 coreWith4194271Without1048573 ∧
      p = 33554167 ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 →
        q ∉ insert 16777183 coreWith4194271Without1048573 → p ≤ q := by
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
  have h16777183 := mem_of_dvd (by norm_num) (by decide) (by decide) hd16777183
  have hePos : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le hePos) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨p, hp, hpCore, hpOptions, hpMin⟩ := second_additional_simple_prime_eq_33554167_after_16777183 hP hzP E
    h4 (Nat.succ_le_of_lt ha) he32 h127 h421 h3391 h6781 h53887
    (fun hp => hn107773 (dvd_of_mem hp)) (fun hp => hn1048573 (dvd_of_mem hp)) h16777183
  have hpSimple : ¬ p ^ 2 ∣ n := by
    intro ht
    exact hzP (((hS p).mp ⟨(hP p hp).1, (hP p hp).2, ht⟩) ▸ hp)
  exact ⟨p, (hP p hp).1, dvd_of_mem hp, hpSimple, hpCore, hpOptions,
    fun _ hq hd hq2 hq53 hqCore => hpMin _ (mem_of_dvd hq hq2 hq53 hd) hqCore⟩

/-- The two-value bound follows from the exact value of the second simple prime. -/
theorem large_h2_second_additional_simple_prime_two_cases_after_16777183 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) (hd16777183 : 16777183 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ insert 16777183 coreWith4194271Without1048573 ∧
      p ∈ ({33554167, 46019263} : Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 →
        q ∉ insert 16777183 coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hd, hs, hpCore, hpEq, hpMin⟩ :=
    large_h2_second_additional_simple_prime_eq_33554167_after_16777183
      h hS he h4 ha hd3391 hd6781 hn107773 hn1048573 hd16777183
  exact ⟨p, hp, hd, hs, hpCore, hpEq.symm ▸ (by decide : 33554167 ∈ ({33554167, 46019263} : Finset ℕ)),
    hpMin⟩

/-- The seven-value bound follows from the two-value refinement. -/
theorem large_h2_second_additional_simple_prime_seven_cases_after_16777183 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) (hd16777183 : 16777183 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p ∉ insert 16777183 coreWith4194271Without1048573 ∧
      p ∈ ({33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} :
        Finset ℕ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 2 → q ≠ 53 →
        q ∉ insert 16777183 coreWith4194271Without1048573 → p ≤ q := by
  obtain ⟨p, hp, hd, hs, hCore, hCases, hMin⟩ :=
    large_h2_second_additional_simple_prime_two_cases_after_16777183
      h hS he h4 ha hd3391 hd6781 hn107773 hn1048573 hd16777183
  have hSub : ({33554167, 46019263} : Finset ℕ) ⊆
      ({33554167, 46019263, 92045311, 111099103, 152450047, 252495391, 304899883} :
        Finset ℕ) := by decide +kernel
  exact ⟨p, hp, hd, hs, hCore, hSub hCases, hMin⟩

end OMA.Erdos1052Z53With421.Branch6781
