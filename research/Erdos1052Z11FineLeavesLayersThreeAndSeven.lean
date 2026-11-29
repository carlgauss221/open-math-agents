import Erdos1052Z11FineLeavesLayerSeven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FineLeavesLayersThreeAndSeven

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound B_nonneg)
open private ratio shifted_fiber_bound split_product from Erdos1052Z11FineLeaves
open private weightedLeaves valuesUsingRatio allExceptions lastCheckedExponent newValue
  no_checked_leaf ratio_one from Erdos1052Z11FineLeavesLayerSeven

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def cutoff (j : Fin 9) : ℕ := if j = 2 then 24 else lastCheckedExponent j

private theorem no_prime_to_cutoff (j : Fin 9) {k : ℕ} (hk : 1 ≤ k)
    (hCut : k ≤ cutoff j) (hne : newValue j k ∉ allExceptions) :
    ¬ (newValue j k).Prime := by
  by_cases hOld : k ≤ lastCheckedExponent j
  · exact no_checked_leaf j hk hOld hne
  have hj : j = 2 := by
    by_contra h
    exact hOld (by simpa only [cutoff, if_neg h] using hCut)
  subst j
  have h20 : 20 < k := lt_of_not_ge hOld
  have h24 : k ≤ 24 := hCut
  interval_cases k
  · exact Nat.not_prime_of_dvd_of_lt (by decide +kernel : 3 ∣ newValue 2 21)
      (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (by decide +kernel : 2693 ∣ newValue 2 22)
      (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (by decide +kernel : 3 ∣ newValue 2 23)
      (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (by decide +kernel : 5 ∣ newValue 2 24)
      (by decide) (by decide +kernel)

private def geometricTail : ℚ :=
  ((5905580032 / 5905580030) * ((2030043136 / 2030043134) * ((22330474496 / 22330474494) * ((15720654045184 / 15720654045182) * ((337748426752 / 337748426750) * ((475549784866816 / 475549784866814) * ((1277111238656 / 1277111238654) * ((6859484192 / 6859484190) * ((75454326112 / 75454326110) * (25937424601 / 25937424598))))))))))

private theorem geometric_bound {R : Finset ℕ}
    (hp : ∀ x ∈ R, x.Prime) (hne : ∀ x ∈ R, x ∉ allExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 11 ^ j) :
    ∏ x ∈ R, ratio x ≤ geometricTail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 10
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by
    intro x hx
    have := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x =
      ∏ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL (j : Fin 9) :
      ∏ x ∈ D ((j : ℕ) + 1), ratio x ≤
        (((2 ^ cutoff j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) /
          (((2 ^ cutoff j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) - 2)) := by
    have hPos : 3 ≤ 2 ^ cutoff j * 11 ^ ((j : ℕ) + 1) := by fin_cases j <;> decide
    refine shifted_fiber_bound hPos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = (j : ℕ) + 1 := by
      change min (J x) 10 = (j : ℕ) + 1 at hgj
      have := j.isLt
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hHit
    have hval : newValue j (K x) = x := by
      rw [newValue, ← he, Nat.add_sub_cancel]
    exact no_prime_to_cutoff j hk hHit (hval.symm ▸ hne x hxR) (hval.symm ▸ hp x hxR)
  have hb1 : (2 ^ cutoff 0 * 11 ^ ((0 : Fin 9).val + 1) : ℕ) = 5905580032 := by decide
  have h1 := hL 0
  rw [hb1] at h1
  have hb2 : (2 ^ cutoff 1 * 11 ^ ((1 : Fin 9).val + 1) : ℕ) = 2030043136 := by decide
  have h2 := hL 1
  rw [hb2] at h2
  have hb3 : (2 ^ cutoff 2 * 11 ^ ((2 : Fin 9).val + 1) : ℕ) = 22330474496 := by decide
  have h3 := hL 2
  rw [hb3] at h3
  have hb4 : (2 ^ cutoff 3 * 11 ^ ((3 : Fin 9).val + 1) : ℕ) = 15720654045184 := by decide
  have h4 := hL 3
  rw [hb4] at h4
  have hb5 : (2 ^ cutoff 4 * 11 ^ ((4 : Fin 9).val + 1) : ℕ) = 337748426752 := by decide
  have h5 := hL 4
  rw [hb5] at h5
  have hb6 : (2 ^ cutoff 5 * 11 ^ ((5 : Fin 9).val + 1) : ℕ) = 475549784866816 := by decide
  have h6 := hL 5
  rw [hb6] at h6
  have hb7 : (2 ^ cutoff 6 * 11 ^ ((6 : Fin 9).val + 1) : ℕ) = 1277111238656 := by decide
  have h7 := hL 6
  rw [hb7] at h7
  have hb8 : (2 ^ cutoff 7 * 11 ^ ((7 : Fin 9).val + 1) : ℕ) = 6859484192 := by decide
  have h8 := hL 7
  rw [hb8] at h8
  have hb9 : (2 ^ cutoff 8 * 11 ^ ((8 : Fin 9).val + 1) : ℕ) = 75454326112 := by decide
  have h9 := hL 8
  rw [hb9] at h9
  have h10 : ∏ x ∈ D 10, ratio x ≤ (11 : ℚ) ^ 10 / ((11 : ℚ) ^ 10 - 3) := by
    apply zleaf_bound (z := 11) (by decide) 10 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 10 = 10 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_singleton]
  have hCap10 := h10
  have hNonneg10 := hn 10
  have hCap9 := mul_le_mul h9 hCap10 hNonneg10 (by norm_num)
  have hNonneg9 := mul_nonneg (hn 9) hNonneg10
  have hCap8 := mul_le_mul h8 hCap9 hNonneg9 (by norm_num)
  have hNonneg8 := mul_nonneg (hn 8) hNonneg9
  have hCap7 := mul_le_mul h7 hCap8 hNonneg8 (by norm_num)
  have hNonneg7 := mul_nonneg (hn 7) hNonneg8
  have hCap6 := mul_le_mul h6 hCap7 hNonneg7 (by norm_num)
  have hNonneg6 := mul_nonneg (hn 6) hNonneg7
  have hCap5 := mul_le_mul h5 hCap6 hNonneg6 (by norm_num)
  have hNonneg5 := mul_nonneg (hn 5) hNonneg6
  have hCap4 := mul_le_mul h4 hCap5 hNonneg5 (by norm_num)
  have hNonneg4 := mul_nonneg (hn 4) hNonneg5
  have hCap3 := mul_le_mul h3 hCap4 hNonneg4 (by norm_num)
  have hNonneg3 := mul_nonneg (hn 3) hNonneg4
  have hCap2 := mul_le_mul h2 hCap3 hNonneg3 (by norm_num)
  have hNonneg2 := mul_nonneg (hn 2) hNonneg3
  have hCap1 := mul_le_mul h1 hCap2 hNonneg2 (by norm_num)
  norm_num [geometricTail] at hCap1 ⊢
  exact hCap1

private def omittedLeaves : Finset ℕ := {253755391}

private def retainedLeaves : Finset ℕ := valuesUsingRatio \ omittedLeaves

/-- The nine-row tail omitting the absent unweighted leaf 253755391. -/
def tailBound : ℚ := (∏ p ∈ retainedLeaves, ratio p) * geometricTail

private theorem unweighted_bound {R : Finset ℕ}
    (hp : ∀ p ∈ R, p.Prime) (hne : ∀ p ∈ R, p ∉ weightedLeaves)
    (ho : ∀ p ∈ R, p ∉ omittedLeaves)
    (hform : ∀ p ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ p + 1 = 2 ^ k * 11 ^ j) :
    ∏ p ∈ R, ratio p ≤ tailBound := by
  let S := R.filter (fun p => p ∉ retainedLeaves)
  have hβ (p : ℕ) (hpR : p ∈ R) : 1 ≤ ratio p ∧ ratio p ≤ ratio p :=
    ⟨ratio_one (hp p hpR).two_le, le_rfl⟩
  have hTwo : ∀ p ∈ retainedLeaves, 2 ≤ p := by decide
  have hCoarse (p : ℕ) (hpR : p ∈ retainedLeaves) : 1 ≤ ratio p :=
    ratio_one (hTwo p hpR)
  have ht := geometric_bound (R := S)
    (fun p hpS => hp p (Finset.mem_filter.mp hpS).1)
    (fun p hpS => by
      obtain ⟨hpR, hpNo⟩ := Finset.mem_filter.mp hpS
      rw [allExceptions, Finset.mem_union]
      exact not_or.mpr ⟨hne p hpR, fun hv => hpNo (Finset.mem_sdiff.mpr ⟨hv, ho p hpR⟩)⟩)
    (fun p hpS => hform p (Finset.mem_filter.mp hpS).1)
  have hn : 0 ≤ ∏ p ∈ retainedLeaves, ratio p :=
    Finset.prod_nonneg fun p hpR => zero_le_one.trans (hCoarse p hpR)
  exact (split_product ratio hβ hCoarse).trans (mul_le_mul_of_nonneg_left ht hn)

/-- Bound the 11-adic leaves when 253755391 is absent. -/
theorem leaf_product (β : ℕ → ℚ) {L : Finset ℕ} (hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, 11 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 11)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hNo253 : 253755391 ∉ L)
    (h43 : 1 ≤ β 43) (h241 : 1 ≤ β 241) (h967 : 1 ≤ β 967)
    (h5323 : 1 ≤ β 5323) (h117127 : 1 ≤ β 117127) (h10307263 : 1 ≤ β 10307263)
    (h7496191 : 1 ≤ β 7496191) (h77948683 : 1 ≤ β 77948683) :
    ∏ p ∈ L, β p ≤
      ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * tailBound) *
        β 7496191 * β 77948683 := by
  classical
  let R := L.filter (fun p => p ∉ weightedLeaves)
  have hD : ∀ p ∈ weightedLeaves, 1 ≤ β p := by
    intro p hp
    simp only [weightedLeaves, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h43
    · exact h241
    · exact h967
    · exact h5323
    · exact h117127
    · exact h10307263
    · exact h7496191
    · exact h77948683
  have htail := unweighted_bound (R := R)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun p hp hOmit => by
      have hpL := (Finset.mem_filter.mp hp).1
      simp only [omittedLeaves, Finset.mem_singleton] at hOmit
      subst p
      exact hNo253 hpL)
    (fun p hp => by
      have hmem := (Finset.mem_filter.mp hp).1
      obtain ⟨hz, hf⟩ := hform p hmem
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 11)
        (Nat.succ_ne_zero p) hf
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp p hmem).1.eq_two_or_odd.resolve_left (hLp p hmem).2
        have hzo : (11 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 11 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  have hcap := (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))
  have hspecial (T : ℚ) : (∏ p ∈ weightedLeaves, β p) * T =
      ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * T) * β 7496191 * β 77948683 := by
    unfold weightedLeaves
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  exact hcap.trans (le_of_eq (hspecial tailBound))

end OMA.Erdos1052Z11FineLeavesLayersThreeAndSeven
