import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11ExteriorSeedBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LargeTailAbundanceGap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg abundance_eq_of_balance)
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000

private theorem one_add_pow_le_linear {x : ℚ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + (2 ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hCoeff : (0 : ℚ) ≤ 2 ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hSq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx1 hx) hCoeff
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by nlinarith only [hSq])

/-- Four large tail primes and two large seed powers contribute only a bounded correction. -/
theorem large_tail_abundance_factor_le {S : Finset ℕ} {m e L : ℕ}
    (hL : 0 < L) (hCard : S.card ≤ 4) (hTail : ∀ p ∈ S, L ≤ p)
    (hm : L ≤ 2 ^ m) (he : L ≤ 11 ^ e) :
    seedRatio m e * ∏ p ∈ S, W p ≤ 1 + 63 / (L : ℚ) := by
  have hLQ : (0 : ℚ) < L := by exact_mod_cast hL
  have hW (p : ℕ) : 0 < W p := zero_lt_one.trans_le (weight_one p)
  have hWeight (p : ℕ) (hp : L ≤ p) : W p ≤ W L := by
    have hpQ : (L : ℚ) ≤ p := by exact_mod_cast hp
    unfold W
    exact add_le_add_right (one_div_le_one_div_of_le hLQ hpQ) _
  have hTailLe : (∏ p ∈ S, W p) ≤ W L ^ 4 := calc
    _ ≤ ∏ _p ∈ S, W L := Finset.prod_le_prod (fun p _ => (hW p).le)
      fun p hp => hWeight p (hTail p hp)
    _ = W L ^ S.card := by simp
    _ ≤ _ := pow_le_pow_right₀ (weight_one L) hCard
  have hSeedLe : seedRatio m e ≤ W L ^ 2 := by
    rw [pow_two]
    simpa only [W, seedRatio, Nat.cast_pow, Nat.cast_ofNat] using
      mul_le_mul (hWeight (2 ^ m) hm) (hWeight (11 ^ e) he) (hW (11 ^ e)).le (hW L).le
  calc
    _ ≤ W L ^ 2 * W L ^ 4 := mul_le_mul hSeedLe hTailLe
      (Finset.prod_nonneg fun p _ => (hW p).le) (by positivity)
    _ = W L ^ 6 := (pow_add _ _ _).symm
    _ ≤ _ := by
      have hInv : 1 / (L : ℚ) ≤ 1 := (div_le_iff₀ hLQ).mpr (by
        have hL : 1 ≤ L := by omega
        exact_mod_cast (show 1 ≤ 1 * L by simpa using hL))
      change (1 + 1 / (L : ℚ)) ^ 6 ≤ _
      simpa only [show (2 : ℚ) ^ 6 - 1 = 63 by norm_num, div_eq_mul_inv, one_mul] using
        one_add_pow_le_linear (x := 1 / (L : ℚ)) (by positivity) hInv 6

/-- A prefix has an integral numerator gap, which six small reciprocal corrections cannot fill. -/
theorem no_abundance_balance_of_large_tail {P D : Finset ℕ} {m e N L : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P) (hDen : (∏ p ∈ D, p) ≤ N)
    (hCard : (P \ D).card ≤ 4) (hTail : ∀ p ∈ P \ D, L ≤ p)
    (hm : L ≤ 2 ^ m) (he : L ≤ 11 ^ e) (hScale : 126 * N < L) :
    seedRatio m e * ∏ p ∈ P, W p ≠ 2 := by
  intro hEq
  let A := ∏ p ∈ D, (p + 1)
  let B := ∏ p ∈ D, p
  have hBQ : (0 : ℚ) < B := by
    exact_mod_cast (Finset.prod_pos fun p hp => hP p (hD hp))
  have hLQ : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have hW (p : ℕ) : 0 < W p := zero_lt_one.trans_le (weight_one p)
  have hRatio : ∏ p ∈ D, W p = (A : ℚ) / B := by
    dsimp only [A, B]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hP p (hD hp)
    unfold W
    field_simp
  have hTailOne : 1 ≤ ∏ p ∈ P \ D, W p := Finset.one_le_prod fun p _ => weight_one p
  have hSeedOne : 1 < seedRatio m e := by
    unfold seedRatio
    have hEleven : (1 : ℚ) ≤ 1 + 1 / 11 ^ e := le_add_of_nonneg_right (by positivity)
    calc
      _ < 1 + 1 / (2 : ℚ) ^ m := lt_add_of_pos_right 1 (by positivity)
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hEleven (by positivity :
        (0 : ℚ) ≤ 1 + 1 / 2 ^ m)
  have hFactorOne : 1 < seedRatio m e * ∏ p ∈ P \ D, W p := by
    refine hSeedOne.trans_le ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hTailOne (seedRatio_nonneg m e)
  have hBalance : (seedRatio m e * ∏ p ∈ P \ D, W p) * ∏ p ∈ D, W p = 2 := by
    rw [mul_assoc, Finset.prod_sdiff hD, hEq]
  have hPrefixPos : 0 < ∏ p ∈ D, W p := Finset.prod_pos fun p _ => hW p
  have hPrefixLt : (A : ℚ) / B < 2 := by
    rw [← hRatio, ← hBalance]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hFactorOne hPrefixPos
  have hExactGap : (A : ℚ) / B + 1 / B ≤ 2 := by
    have hGap : A + 1 ≤ 2 * B := Nat.succ_le_of_lt (by
      exact_mod_cast (div_lt_iff₀ hBQ).mp hPrefixLt)
    rw [← add_div]
    exact (div_le_iff₀ hBQ).mpr (by exact_mod_cast hGap)
  have hFactorBound := large_tail_abundance_factor_le (show 0 < L by omega) hCard hTail hm he
  have hMargin : (126 : ℚ) / L < 1 / B := by
    apply (div_lt_div_iff₀ hLQ hBQ).mpr
    have h := (Nat.mul_le_mul_left 126 hDen).trans_lt hScale
    exact_mod_cast (show 126 * B < 1 * L by simpa using h)
  have hExtra : (63 / (L : ℚ)) * ((A : ℚ) / B) ≤ 126 / L := calc
    _ ≤ (63 / (L : ℚ)) * 2 := mul_le_mul_of_nonneg_left hPrefixLt.le (by positivity)
    _ = _ := by ring
  apply (lt_irrefl (2 : ℚ))
  calc
    _ = (seedRatio m e * ∏ p ∈ P \ D, W p) * ((A : ℚ) / B) := by rw [← hRatio, hBalance]
    _ ≤ (1 + 63 / (L : ℚ)) * ((A : ℚ) / B) :=
      mul_le_mul_of_nonneg_right hFactorBound (by rw [← hRatio]; exact hPrefixPos.le)
    _ ≤ (A : ℚ) / B + 126 / L := by rw [add_mul, one_mul]; exact add_le_add_right hExtra _
    _ < (A : ℚ) / B + 1 / B := add_lt_add_right hMargin _
    _ ≤ 2 := hExactGap

/-- The certified cores and ten small exteriors have a uniformly bounded product. -/
theorem core45_ten_small_product_le {b : ℕ} {U : Finset ℕ}
    (hb : b ∈ partners) (hDisjoint : Disjoint (coreWith2179742219647188991 b) U)
    (hUCard : U.card = 10) (hSmall : ∀ p ∈ U, p < 52 * 10 ^ 28) :
    (∏ p ∈ coreWith2179742219647188991 b ∪ U, p) ≤ (10 : ℕ) ^ 1155 := by
  have hCore : ∀ a ∈ partners, (∏ p ∈ coreWith2179742219647188991 a, p) ≤ (10 : ℕ) ^ 855 := by
    decide +kernel
  have hU : (∏ p ∈ U, p) ≤ (10 : ℕ) ^ 300 := calc
    _ ≤ ((10 : ℕ) ^ 30) ^ U.card := Finset.prod_le_pow_card U id _ fun p hp =>
      (hSmall p hp).le.trans (by decide)
    _ = _ := by rw [hUCard, ← pow_mul]
  rw [Finset.prod_union hDisjoint]
  calc
    _ ≤ (10 : ℕ) ^ 855 * 10 ^ 300 := Nat.mul_le_mul (hCore b hb) hU
    _ = _ := (pow_add _ _ _).symm

/-- Ten small exteriors and a sufficiently large remaining tail contradict the balance. -/
theorem far_ten_small_with_large_tail_impossible {P U : Finset ℕ} {m e b : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hb : b ∈ partners) (hC : coreWith2179742219647188991 b ⊆ P)
    (hU : U ⊆ P \ coreWith2179742219647188991 b)
    (hUCard : U.card = 10) (hSmall : ∀ p ∈ U, p < 52 * 10 ^ 28)
    (hTailCard : (P \ (coreWith2179742219647188991 b ∪ U)).card ≤ 4)
    (hTail : ∀ p ∈ P \ (coreWith2179742219647188991 b ∪ U), 10 ^ 1198 ≤ p)
    (hm : 12530018 ≤ m) (he : 3579647 < e) : False := by
  have hDisjoint : Disjoint (coreWith2179742219647188991 b) U :=
    Finset.disjoint_left.mpr fun p hpC hpU => (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hD := Finset.union_subset hC (hU.trans Finset.sdiff_subset)
  have hmLarge : (10 : ℕ) ^ 1198 ≤ 2 ^ m := calc
    _ ≤ ((2 : ℕ) ^ 4) ^ 1198 := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (4 * 1198) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have heLarge : (10 : ℕ) ^ 1198 ≤ 11 ^ e :=
    (Nat.pow_le_pow_left (by decide : (10 : ℕ) ≤ 11) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact no_abundance_balance_of_large_tail (fun p hp => (hP p hp).1.pos) hD
    (core45_ten_small_product_le hb hDisjoint hUCard hSmall) hTailCard hTail hmLarge heLarge
    (by decide +kernel) (abundance_eq_of_balance hP E)

end OMA.Erdos1052Z11LargeTailAbundanceGap
