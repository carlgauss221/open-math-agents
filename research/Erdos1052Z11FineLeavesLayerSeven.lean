import Erdos1052Z11FineLeavesExtended
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FineLeavesLayerSeven

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound B_nonneg)
open private ratio shifted_fiber_bound split_product from Erdos1052Z11FineLeaves
open private layerCutoff leafValue rowExceptions no_early_large_leaf from Erdos1052Z11FineLeavesExtended

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private def weightedLeaves : Finset ℕ := {43, 241, 967, 5323, 117127, 10307263, 7496191, 77948683}

private def valuesUsingRatio : Finset ℕ := {738197503, 253755391, 1965081755647, 7860327022591, 42218553343, 59443723108351, 428717761, 1714871047}

private def allExceptions : Finset ℕ := weightedLeaves ∪ valuesUsingRatio

private def firstNewExponent : Fin 9 → ℕ := ![26, 21, 17, 27, 18, 25, 2, 1, 1]

private def lastCheckedExponent : Fin 9 → ℕ := ![29, 24, 20, 30, 21, 28, 16, 5, 5]

/-- Proper divisors for the new cells. Zero marks an explicitly retained candidate. -/
private def newDivisors (j : Fin 9) : Array ℕ :=
  match j.val with
  | 0 => #[0, 3, 5, 3]
  | 1 => #[0, 3, 7, 3]
  | 2 => #[3, 7, 3, 5]
  | 3 => #[0, 3, 0, 3]
  | 4 => #[0, 3, 5, 3]
  | 5 => #[0, 3, 7, 3]
  | 6 => #[0, 3, 5, 3, 19, 3, 5, 3, 7, 3, 5, 3, 43, 3, 5]
  | 7 => #[0, 3, 0, 3, 7]
  | 8 => #[3, 127, 3, 5, 3]
  | _ => #[]

private def newValue (j : Fin 9) (k : ℕ) : ℕ := 2 ^ k * 11 ^ ((j : ℕ) + 1) - 1

private def checkedCell (j : Fin 9) (i : Fin 15) : Bool :=
  let k := (i : ℕ) + firstNewExponent j
  let p := newValue j k
  let d := (newDivisors j).getD i 0
  if k ≤ lastCheckedExponent j ∧ p ∉ allExceptions then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checkedRows (j : Fin 9) : (List.finRange 15).all (checkedCell j) = true := by
  fin_cases j <;> rfl

private theorem firstNewExponent_of_old (j : Fin 7) :
    firstNewExponent ⟨(j : ℕ), j.isLt.trans (by decide : 7 < 9)⟩ = layerCutoff j + 1 := by
  fin_cases j <;> rfl

private theorem no_checked_leaf (j : Fin 9) {k : ℕ} (hk : 1 ≤ k)
    (hCut : k ≤ lastCheckedExponent j) (hne : newValue j k ∉ allExceptions) :
    ¬ (newValue j k).Prime := by
  by_cases hkNew : firstNewExponent j ≤ k
  · have hWidth : lastCheckedExponent j < firstNewExponent j + 15 := by
      fin_cases j <;> decide
    let i : Fin 15 := ⟨k - firstNewExponent j, by omega⟩
    have hs : (i : ℕ) + firstNewExponent j = k := Nat.sub_add_cancel hkNew
    have hr := List.all_eq_true.mp (checkedRows j) i (by simp)
    have hd : 1 < (newDivisors j).getD i 0 ∧
        (newDivisors j).getD i 0 < newValue j k ∧
        (newDivisors j).getD i 0 ∣ newValue j k := by
      apply of_decide_eq_true
      simpa only [checkedCell, hs, if_pos (And.intro hCut hne)] using hr
    exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1
  · have hj : (j : ℕ) < 7 ∨ firstNewExponent j = 1 := by
      fin_cases j <;> decide
    have hjOld : (j : ℕ) < 7 := hj.resolve_right (fun h => hkNew (h ▸ hk))
    let jOld : Fin 7 := ⟨j, hjOld⟩
    have hs : firstNewExponent j = layerCutoff jOld + 1 := by
      simpa only [jOld] using firstNewExponent_of_old jOld
    have hOld : k ≤ layerCutoff jOld := by omega
    have hOldMax : ∀ i : Fin 7, layerCutoff i ≤ 26 := by
      intro i
      fin_cases i <;> decide
    let kOld : Fin 27 := ⟨k, (hOld.trans (hOldMax jOld)).trans_lt (by decide)⟩
    have hincl : rowExceptions ⊆ allExceptions := by decide
    exact no_early_large_leaf jOld kOld hk hOld (fun hm => hne (hincl hm))

private def geometricTail : ℚ :=
  ((5905580032 / 5905580030) * ((2030043136 / 2030043134) * ((1395654656 / 1395654654) * ((15720654045184 / 15720654045182) * ((337748426752 / 337748426750) * ((475549784866816 / 475549784866814) * ((1277111238656 / 1277111238654) * ((6859484192 / 6859484190) * ((75454326112 / 75454326110) * (25937424601 / 25937424598))))))))))

private def coarseFactor : ℚ :=
  ((738197504 / 738197502) * ((253755392 / 253755390) * ((1965081755648 / 1965081755646) * ((7860327022592 / 7860327022590) * ((42218553344 / 42218553342) * ((59443723108352 / 59443723108350) * ((428717762 / 428717760) * (1714871048 / 1714871046))))))))

/-- The nine finite layers, the retained unweighted leaves and the layers from ten onward. -/
def tailBound : ℚ := coarseFactor * geometricTail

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
        (((2 ^ lastCheckedExponent j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) /
          (((2 ^ lastCheckedExponent j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) - 2)) := by
    have hPos : 3 ≤ 2 ^ lastCheckedExponent j * 11 ^ ((j : ℕ) + 1) := by fin_cases j <;> decide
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
    exact no_checked_leaf j hk hHit (hval.symm ▸ hne x hxR) (hval.symm ▸ hp x hxR)
  have hb1 : (2 ^ lastCheckedExponent 0 * 11 ^ ((0 : Fin 9).val + 1) : ℕ) = 5905580032 := by decide
  have h1 := hL 0
  rw [hb1] at h1
  have hb2 : (2 ^ lastCheckedExponent 1 * 11 ^ ((1 : Fin 9).val + 1) : ℕ) = 2030043136 := by decide
  have h2 := hL 1
  rw [hb2] at h2
  have hb3 : (2 ^ lastCheckedExponent 2 * 11 ^ ((2 : Fin 9).val + 1) : ℕ) = 1395654656 := by decide
  have h3 := hL 2
  rw [hb3] at h3
  have hb4 : (2 ^ lastCheckedExponent 3 * 11 ^ ((3 : Fin 9).val + 1) : ℕ) = 15720654045184 := by decide
  have h4 := hL 3
  rw [hb4] at h4
  have hb5 : (2 ^ lastCheckedExponent 4 * 11 ^ ((4 : Fin 9).val + 1) : ℕ) = 337748426752 := by decide
  have h5 := hL 4
  rw [hb5] at h5
  have hb6 : (2 ^ lastCheckedExponent 5 * 11 ^ ((5 : Fin 9).val + 1) : ℕ) = 475549784866816 := by decide
  have h6 := hL 5
  rw [hb6] at h6
  have hb7 : (2 ^ lastCheckedExponent 6 * 11 ^ ((6 : Fin 9).val + 1) : ℕ) = 1277111238656 := by decide
  have h7 := hL 6
  rw [hb7] at h7
  have hb8 : (2 ^ lastCheckedExponent 7 * 11 ^ ((7 : Fin 9).val + 1) : ℕ) = 6859484192 := by decide
  have h8 := hL 7
  rw [hb8] at h8
  have hb9 : (2 ^ lastCheckedExponent 8 * 11 ^ ((8 : Fin 9).val + 1) : ℕ) = 75454326112 := by decide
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

private theorem ratio_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ ratio p := by
  have hp' : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  rw [ratio, le_div_iff₀ (by linarith)]
  linarith

private theorem unweighted_bound {R : Finset ℕ}
    (hp : ∀ x ∈ R, x.Prime) (hne : ∀ x ∈ R, x ∉ weightedLeaves)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 11 ^ j) :
    ∏ x ∈ R, ratio x ≤ tailBound := by
  let S := R.filter (fun x => x ∉ valuesUsingRatio)
  have hβ (x : ℕ) (hx : x ∈ R) : 1 ≤ ratio x ∧ ratio x ≤ ratio x :=
    ⟨ratio_one (hp x hx).two_le, le_rfl⟩
  have hCoarse (x : ℕ) (hx : x ∈ valuesUsingRatio) : 1 ≤ ratio x := by
    apply ratio_one
    simp only [valuesUsingRatio, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ht := geometric_bound (R := S)
    (fun x hx => hp x (Finset.mem_filter.mp hx).1)
    (fun x hx => by
      rw [allExceptions, Finset.mem_union]
      exact not_or.mpr ⟨hne x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
    (fun x hx => hform x (Finset.mem_filter.mp hx).1)
  have eq : (∏ x ∈ valuesUsingRatio, ratio x) = coarseFactor := by decide +kernel
  have hn : 0 ≤ ∏ x ∈ valuesUsingRatio, ratio x :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hCoarse x hx)
  exact (split_product ratio hβ hCoarse).trans (by
    rw [tailBound, ← eq]
    exact mul_le_mul_of_nonneg_left ht hn)

/-- Bound the 11-adic leaves with eight individually weighted primes. -/
theorem leaf_product (β : ℕ → ℚ) {L : Finset ℕ} (hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, 11 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 11)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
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
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
      have hmem := (Finset.mem_filter.mp hp).1
      obtain ⟨hz, hf⟩ := hform p hmem
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 11) (by omega) hf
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

theorem tailBound_lt : tailBound < (1000000022875 : ℚ) / 1000000000000 := by
  decide +kernel

end OMA.Erdos1052Z11FineLeavesLayerSeven
