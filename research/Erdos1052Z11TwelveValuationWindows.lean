import Erdos1052Z11WeightedSecondExteriorAfterCore45
import Erdos1052Z11ShortFourthExterior
import Erdos1052Z11SingleExteriorGapData

namespace OMA.Erdos1052Z11TwelveValuationWindows

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts core_products_eq)

set_option exponentiation.threshold 1024

private theorem successor_val_le {a p cutoff k : ℕ} (ha : 0 < a)
    (hp : p < cutoff) (hc : cutoff < a ^ (k + 1)) :
    padicValNat a (p + 1) ≤ k := by
  apply Nat.le_of_not_gt
  intro hk
  have hDvd : a ^ padicValNat a (p + 1) ∣ p + 1 := pow_padicValNat_dvd
  have hLe : a ^ (k + 1) ≤ p + 1 :=
    (Nat.pow_le_pow_right ha hk).trans (Nat.le_of_dvd (Nat.succ_pos p) hDvd)
  exact (not_le_of_gt hc) (hLe.trans hp)

private theorem sum_fold_insert_le (f : ℕ → ℕ) (xs : List ℕ) (C : Finset ℕ) :
    (∑ a ∈ xs.foldl (fun T x => insert x T) C, f a) ≤
      (∑ a ∈ C, f a) + (xs.map f).sum := by
  induction xs generalizing C with
  | nil => simp
  | cons x xs ih =>
    have hStep : (∑ a ∈ insert x C, f a) ≤ (∑ a ∈ C, f a) + f x := by
      by_cases hx : x ∈ C
      · rw [Finset.insert_eq_of_mem hx]
        exact Nat.le_add_right _ _
      · rw [Finset.sum_insert hx, Nat.add_comm (f x)]
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_assoc] using
      (ih (insert x C)).trans (Nat.add_le_add_right hStep (xs.map f).sum)

private theorem prod_fold_insert_le (xs : List ℕ) (C : Finset ℕ) :
    (∏ a ∈ xs.foldl (fun T x => insert x T) C, a) ≤ (∏ a ∈ C, a) * xs.prod := by
  induction xs generalizing C with
  | nil => simp
  | cons x xs ih =>
    have hStep : (∏ a ∈ insert x C, a) ≤ (∏ a ∈ C, a) * x := by
      by_cases hx : x ∈ C
      · rw [Finset.insert_eq_of_mem hx]
        by_cases hx0 : x = 0
        · rw [Finset.prod_eq_zero (f := fun a : ℕ => a) hx hx0, Nat.zero_mul]
        · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx0)
      · rw [Finset.prod_insert hx, Nat.mul_comm x]
    simpa only [List.foldl_cons, List.prod_cons, Nat.mul_assoc] using
      (ih (insert x C)).trans (Nat.mul_le_mul_right xs.prod hStep)

private theorem core_eleven_sum_le {b : ℕ} (hb : b ∈ partners) :
    (∑ a ∈ coreWith2179742219647188991 b, padicValNat 11 (a + 1)) ≤ 77 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private def elevenCaps : List ℕ :=
  [600000000000000000000, 900000000000000000000, 4700000000000000000000,
    4700000000000000000000, 134000000000000000000000, 2340000000000000000000000,
    134000000000000000000000000, 1000000000000000000000000000,
    13400000000000000000000000000, 52 * 10 ^ 28, 5 * 10 ^ 59]

private theorem core_and_caps_product_lt {b : ℕ} (hb : b ∈ partners) :
    2 * ((coreProducts b).2 * elevenCaps.prod) + 1 < 11 ^ 631 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

/-- The eleven ordered exterior cuts bound the binary valuation contribution,
the sum of 11-adic successor valuations, and the doubled product plus one. -/
theorem valuation_windows {b p q r s t u v w y x z : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrs : r < s)
    (hsList : s ∈ shortFourthCandidates b)
    (htHi : t < 134000000000000000000000) (huHi : u < 2340000000000000000000000)
    (hvHi : v < 134000000000000000000000000) (hwHi : w < 1000000000000000000000000000)
    (hyHi : y < 13400000000000000000000000000) (hxHi : x < 52 * 10 ^ 28) (hzHi : z < 5 * 10 ^ 59) :
    let C := coreWith2179742219647188991 b
    let D := insert z (insert x (insert y (insert w (insert v (insert u (insert t
      (insert s (insert r (insert q (insert p C))))))))))
    (380 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) +
      padicValNat 2 (s + 1) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) +
      padicValNat 2 (v + 1) + padicValNat 2 (w + 1) + padicValNat 2 (y + 1) +
      padicValNat 2 (x + 1) + padicValNat 2 (z + 1) ≤ 1380) ∧
    (∑ a ∈ D, padicValNat 11 (a + 1)) ≤ 363 ∧
    2 * (∏ a ∈ D, a) + 1 < 11 ^ 631 := by
  obtain ⟨hpHi, hqHi⟩ :=
    (Finset.mem_filter.mp (show (p, q) ∈ (weightedSecondPairs b) from hPair)).2
  have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
  have hrHi := hrs.trans hsHi
  refine ⟨?_, ?_, ?_⟩
  · have hp2 : padicValNat 2 (p + 1) ≤ 69 := successor_val_le (by decide) hpHi (by decide)
    have hq2 : padicValNat 2 (q + 1) ≤ 69 := successor_val_le (by decide) hqHi (by decide)
    have hr2 : padicValNat 2 (r + 1) ≤ 71 := successor_val_le (by decide) hrHi (by decide)
    have hs2 : padicValNat 2 (s + 1) ≤ 71 := successor_val_le (by decide) hsHi (by decide)
    have ht2 : padicValNat 2 (t + 1) ≤ 76 := successor_val_le (by decide) htHi (by decide)
    have hu2 : padicValNat 2 (u + 1) ≤ 80 := successor_val_le (by decide) huHi (by decide)
    have hv2 : padicValNat 2 (v + 1) ≤ 86 := successor_val_le (by decide) hvHi (by decide)
    have hw2 : padicValNat 2 (w + 1) ≤ 89 := successor_val_le (by decide) hwHi (by decide)
    have hy2 : padicValNat 2 (y + 1) ≤ 93 := successor_val_le (by decide) hyHi (by decide)
    have hx2 : padicValNat 2 (x + 1) ≤ 98 := successor_val_le (by decide) hxHi (by decide)
    have hz2 : padicValNat 2 (z + 1) ≤ 198 := successor_val_le (by decide) hzHi (by decide)
    omega
  · have hp11 : padicValNat 11 (p + 1) ≤ 19 := successor_val_le (by decide) hpHi (by decide)
    have hq11 : padicValNat 11 (q + 1) ≤ 20 := successor_val_le (by decide) hqHi (by decide)
    have hr11 : padicValNat 11 (r + 1) ≤ 20 := successor_val_le (by decide) hrHi (by decide)
    have hs11 : padicValNat 11 (s + 1) ≤ 20 := successor_val_le (by decide) hsHi (by decide)
    have ht11 : padicValNat 11 (t + 1) ≤ 22 := successor_val_le (by decide) htHi (by decide)
    have hu11 : padicValNat 11 (u + 1) ≤ 23 := successor_val_le (by decide) huHi (by decide)
    have hv11 : padicValNat 11 (v + 1) ≤ 25 := successor_val_le (by decide) hvHi (by decide)
    have hw11 : padicValNat 11 (w + 1) ≤ 25 := successor_val_le (by decide) hwHi (by decide)
    have hy11 : padicValNat 11 (y + 1) ≤ 27 := successor_val_le (by decide) hyHi (by decide)
    have hx11 : padicValNat 11 (x + 1) ≤ 28 := successor_val_le (by decide) hxHi (by decide)
    have hz11 : padicValNat 11 (z + 1) ≤ 57 := successor_val_le (by decide) hzHi (by decide)
    have hCore := core_eleven_sum_le hb
    have hSum := sum_fold_insert_le (fun a => padicValNat 11 (a + 1))
      [p, q, r, s, t, u, v, w, y, x, z] (coreWith2179742219647188991 b)
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero] at hSum
    omega
  · let X := [p, q, r, s, t, u, v, w, y, x, z]
    have hProd := prod_fold_insert_le X (coreWith2179742219647188991 b)
    have hDen := congrArg Prod.snd (core_products_eq hb)
    change (coreProducts b).2 = ∏ a ∈ coreWith2179742219647188991 b, a at hDen
    rw [← hDen] at hProd
    have hCap : X.prod ≤ elevenCaps.prod := by
      simp only [X, elevenCaps, List.prod_cons, List.prod_nil, Nat.mul_one]
      gcongr
    have hLe := hProd.trans (Nat.mul_le_mul_left (coreProducts b).2 hCap)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hLe) 1).trans_lt (core_and_caps_product_lt hb)

end OMA.Erdos1052Z11TwelveValuationWindows
