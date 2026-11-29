import Erdos1052Z11WeightedLeavesLayerOne37
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WeightedLeavesThroughTwelve

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound B_nonneg)
open private ratio shifted_fiber_bound split_product from Erdos1052Z11FineLeaves
open private ratio_one from Erdos1052Z11FineLeavesLayerSeven
open private extendedExceptions from Erdos1052Z11WeightedLeavesAfter119002003LayerTwo
open private cutoff no_prime_through_layer_one from Erdos1052Z11WeightedLeavesLayerOne37
open private remaining from Erdos1052Z11WeightedLeaves1714871047

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def firstNew : Fin 12 → ℕ := ![38, 32, 25, 31, 22, 29, 17, 6, 6, 1, 1, 1]

private def lastChecked : Fin 12 → ℕ := ![44, 40, 37, 33, 30, 28, 23, 19, 16, 12, 9, 5]

private def added : Finset ℕ := {16630113370111, 27437936767, 7024111812607, 2414538435583, 18259946919103}

private def exceptions : Finset ℕ := extendedExceptions ∪ added

private def value (j : Fin 12) (k : ℕ) : ℕ := 2 ^ k * 11 ^ ((j : ℕ) + 1) - 1

/-- Proper divisors of new candidates, with zero for a retained candidate. -/
private def divisors (j : Fin 12) : Array ℕ :=
  match j.val with
  | 0 => #[269, 3, 5, 3, 19, 3, 5]
  | 1 => #[3, 409007, 3, 7, 3, 0, 3, 17, 3]
  | 2 => #[3, 4973, 3, 5, 3, 7, 3, 5, 3, 43, 3, 5, 3]
  | 3 => #[7, 3, 2719]
  | 4 => #[53, 3, 5, 3, 7, 3, 5, 3, 19]
  | 5 => #[]
  | 6 => #[3, 1709, 3, 5, 3, 7, 3]
  | 7 => #[3, 0, 3, 7079, 3, 7, 3, 89, 3, 0, 3, 7, 3, 23]
  | 8 => #[7, 3, 5, 3, 0, 3, 5, 3, 107, 3, 5]
  | 9 => #[7, 3, 17, 3, 41, 3, 7, 3, 828889, 3, 17, 3]
  | 10 => #[3, 7, 3, 5, 3, 0, 3, 5, 3]
  | 11 => #[23, 3, 7, 3, 2999]
  | _ => #[]

private def checkedCell (j : Fin 12) (i : Fin 14) : Bool :=
  let k := (i : ℕ) + firstNew j
  let p := value j k
  let d := (divisors j).getD i 0
  if k ≤ lastChecked j ∧ p ∉ exceptions then decide (1 < d ∧ d < p ∧ d ∣ p) else true

private theorem checkedRows (j : Fin 12) : (List.finRange 14).all (checkedCell j) = true := by
  fin_cases j <;> rfl

private theorem firstNew_eq (j : Fin 9) :
    firstNew ⟨(j : ℕ), j.isLt.trans (by decide : 9 < 12)⟩ = cutoff j + 1 := by
  fin_cases j <;> rfl

private theorem no_prime_through_cutoff (j : Fin 12) {k : ℕ} (hk : 1 ≤ k)
    (hCut : k ≤ lastChecked j) (hne : value j k ∉ exceptions) : ¬ (value j k).Prime := by
  by_cases hNew : firstNew j ≤ k
  · have hWidth : lastChecked j < firstNew j + 14 := by fin_cases j <;> decide
    let i : Fin 14 := ⟨k - firstNew j, by omega⟩
    have hs : (i : ℕ) + firstNew j = k := Nat.sub_add_cancel hNew
    have hr := List.all_eq_true.mp (checkedRows j) i (by simp)
    have hd : 1 < (divisors j).getD i 0 ∧ (divisors j).getD i 0 < value j k ∧
        (divisors j).getD i 0 ∣ value j k := by
      apply of_decide_eq_true
      simpa only [checkedCell, hs, if_pos (And.intro hCut hne)] using hr
    exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1
  · have hc : (j : ℕ) < 9 ∨ firstNew j = 1 := by fin_cases j <;> decide
    have hj : (j : ℕ) < 9 := hc.resolve_right (fun h => hNew (h ▸ hk))
    let jOld : Fin 9 := ⟨j, hj⟩
    have hs : firstNew j = cutoff jOld + 1 := by
      simpa only [jOld] using firstNew_eq jOld
    have hOld : k ≤ cutoff jOld := by omega
    exact no_prime_through_layer_one jOld hk hOld (fun hp => hne (Finset.mem_union_left _ hp))

private def geometricTail : ℚ :=
  ((193514046488576 / 193514046488574) * ((133040906960896 / 133040906960894) * ((182931247071232 / 182931247071230) * ((125765232361472 / 125765232361470) * ((172927194497024 / 172927194497022) * ((475549784866816 / 475549784866814) * ((163470238547968 / 163470238547966) * ((112385789001728 / 112385789001726) * ((154530459877376 / 154530459877374) * ((106239691165696 / 106239691165694) * ((146079575352832 / 146079575352830) * ((100429708055072 / 100429708055070) * (34522712143931 / 34522712143928)))))))))))))

private theorem geometric_bound {R : Finset ℕ}
    (hp : ∀ x ∈ R, x.Prime) (hne : ∀ x ∈ R, x ∉ exceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 11 ^ j) :
    ∏ x ∈ R, ratio x ≤ geometricTail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 13
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ) := by
    intro x hx
    have := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x =
      ∏ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL (j : Fin 12) :
      ∏ x ∈ D ((j : ℕ) + 1), ratio x ≤
        (((2 ^ lastChecked j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) /
          (((2 ^ lastChecked j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) - 2)) := by
    have hPos : 3 ≤ 2 ^ lastChecked j * 11 ^ ((j : ℕ) + 1) := by fin_cases j <;> decide
    refine shifted_fiber_bound hPos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = (j : ℕ) + 1 := by
      change min (J x) 13 = (j : ℕ) + 1 at hgj
      have := j.isLt
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hHit
    have hval : value j (K x) = x := by
      rw [value, ← he, Nat.add_sub_cancel]
    exact no_prime_through_cutoff j hk hHit (hval.symm ▸ hne x hxR) (hval.symm ▸ hp x hxR)
  have hb1 : (2 ^ lastChecked 0 * 11 ^ ((0 : Fin 12).val + 1) : ℕ) = 193514046488576 := by decide
  have h1 := hL 0
  rw [hb1] at h1
  have hb2 : (2 ^ lastChecked 1 * 11 ^ ((1 : Fin 12).val + 1) : ℕ) = 133040906960896 := by decide
  have h2 := hL 1
  rw [hb2] at h2
  have hb3 : (2 ^ lastChecked 2 * 11 ^ ((2 : Fin 12).val + 1) : ℕ) = 182931247071232 := by decide
  have h3 := hL 2
  rw [hb3] at h3
  have hb4 : (2 ^ lastChecked 3 * 11 ^ ((3 : Fin 12).val + 1) : ℕ) = 125765232361472 := by decide
  have h4 := hL 3
  rw [hb4] at h4
  have hb5 : (2 ^ lastChecked 4 * 11 ^ ((4 : Fin 12).val + 1) : ℕ) = 172927194497024 := by decide
  have h5 := hL 4
  rw [hb5] at h5
  have hb6 : (2 ^ lastChecked 5 * 11 ^ ((5 : Fin 12).val + 1) : ℕ) = 475549784866816 := by decide
  have h6 := hL 5
  rw [hb6] at h6
  have hb7 : (2 ^ lastChecked 6 * 11 ^ ((6 : Fin 12).val + 1) : ℕ) = 163470238547968 := by decide
  have h7 := hL 6
  rw [hb7] at h7
  have hb8 : (2 ^ lastChecked 7 * 11 ^ ((7 : Fin 12).val + 1) : ℕ) = 112385789001728 := by decide
  have h8 := hL 7
  rw [hb8] at h8
  have hb9 : (2 ^ lastChecked 8 * 11 ^ ((8 : Fin 12).val + 1) : ℕ) = 154530459877376 := by decide
  have h9 := hL 8
  rw [hb9] at h9
  have hb10 : (2 ^ lastChecked 9 * 11 ^ ((9 : Fin 12).val + 1) : ℕ) = 106239691165696 := by decide
  have h10 := hL 9
  rw [hb10] at h10
  have hb11 : (2 ^ lastChecked 10 * 11 ^ ((10 : Fin 12).val + 1) : ℕ) = 146079575352832 := by decide
  have h11 := hL 10
  rw [hb11] at h11
  have hb12 : (2 ^ lastChecked 11 * 11 ^ ((11 : Fin 12).val + 1) : ℕ) = 100429708055072 := by decide
  have h12 := hL 11
  rw [hb12] at h12
  have h13 : ∏ x ∈ D 13, ratio x ≤ (11 : ℚ) ^ 13 / ((11 : ℚ) ^ 13 - 3) := by
    apply zleaf_bound (z := 11) (by decide) 13 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 13 = 13 at hgj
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
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),
    Finset.prod_singleton]
  have hCap13 := h13
  have hNonneg13 := hn 13
  have hCap12 := mul_le_mul h12 hCap13 hNonneg13 (by norm_num)
  have hNonneg12 := mul_nonneg (hn 12) hNonneg13
  have hCap11 := mul_le_mul h11 hCap12 hNonneg12 (by norm_num)
  have hNonneg11 := mul_nonneg (hn 11) hNonneg12
  have hCap10 := mul_le_mul h10 hCap11 hNonneg11 (by norm_num)
  have hNonneg10 := mul_nonneg (hn 10) hNonneg11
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

/-- Retain the earlier weights and bound the newly retained candidates by their full ratios. -/
def weighted : Finset ℕ := OMA.Erdos1052Z11WeightedLeavesLayerOne37.weighted

private def retained : Finset ℕ := remaining ∪ added

/-- The geometric tail with finite checking through layer twelve. -/
def tailBound : ℚ := (∏ p ∈ retained, ratio p) * geometricTail

private theorem unweighted_bound {R : Finset ℕ}
    (hp : ∀ x ∈ R, x.Prime) (hne : ∀ x ∈ R, x ∉ weighted)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 11 ^ j) :
    ∏ x ∈ R, ratio x ≤ tailBound := by
  let S := R.filter (fun p => p ∉ retained)
  have hCover : ∀ p ∈ exceptions, p ∈ weighted ∨ p ∈ retained := by decide +kernel
  have hβ (p : ℕ) (hpR : p ∈ R) : 1 ≤ ratio p ∧ ratio p ≤ ratio p :=
    ⟨ratio_one (hp p hpR).two_le, le_rfl⟩
  have hTwo : ∀ p ∈ retained, 2 ≤ p := by decide
  have hRetained (p : ℕ) (hpR : p ∈ retained) : 1 ≤ ratio p :=
    ratio_one (hTwo p hpR)
  have ht := geometric_bound (R := S)
    (fun p hpS => hp p (Finset.mem_filter.mp hpS).1)
    (fun p hpS hx => by
      obtain ⟨hpR, hpNo⟩ := Finset.mem_filter.mp hpS
      exact (hCover p hx).elim (hne p hpR) hpNo)
    (fun p hpS => hform p (Finset.mem_filter.mp hpS).1)
  have hn : 0 ≤ ∏ p ∈ retained, ratio p :=
    Finset.prod_nonneg fun p hpR => zero_le_one.trans (hRetained p hpR)
  exact (split_product ratio hβ hRetained).trans (mul_le_mul_of_nonneg_left ht hn)

/-- Bound the 11-adic leaves after extending twelve layers. -/
theorem leaf_product (β : ℕ → ℚ) {L : Finset ℕ} (hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, 11 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 11)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hOne : ∀ p : ℕ, 2 ≤ p → 1 ≤ β p) :
    ∏ p ∈ L, β p ≤ (∏ p ∈ weighted, β p) * tailBound := by
  let R := L.filter (fun p => p ∉ weighted)
  have hTwo : ∀ p ∈ weighted, 2 ≤ p := by decide
  have hD (p : ℕ) (hp : p ∈ weighted) : 1 ≤ β p := hOne p (hTwo p hp)
  have htail := unweighted_bound (R := R)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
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
  exact (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

end OMA.Erdos1052Z11WeightedLeavesThroughTwelve
