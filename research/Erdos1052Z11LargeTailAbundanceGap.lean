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

private theorem weight_at_floor {p L : ℕ} (hL : 0 < L) (hp : L ≤ p) : W p ≤ W L := by
  have hLQ : (0 : ℚ) < L := by exact_mod_cast hL
  have hpQ : (L : ℚ) ≤ p := by exact_mod_cast hp
  unfold W
  exact add_le_add_right (one_div_le_one_div_of_le hLQ hpQ) _

private theorem tail_weights_le_pow {S : Finset ℕ} {L k : ℕ}
    (hL : 0 < L) (hCard : S.card ≤ k) (hTail : ∀ p ∈ S, L ≤ p) :
    (∏ p ∈ S, W p) ≤ W L ^ k := calc
  _ ≤ ∏ _p ∈ S, W L := Finset.prod_le_prod (fun p _ => zero_le_one.trans (weight_one p))
    fun p hp => weight_at_floor hL (hTail p hp)
  _ = W L ^ S.card := by simp
  _ ≤ _ := pow_le_pow_right₀ (weight_one L) hCard

private theorem tail_weights_le_pow_four {S : Finset ℕ} {L : ℕ}
    (hL : 0 < L) (hCard : S.card ≤ 4) (hTail : ∀ p ∈ S, L ≤ p) :
    (∏ p ∈ S, W p) ≤ W L ^ 4 :=
  tail_weights_le_pow hL hCard hTail

private theorem weight_pow_le_linear {L : ℕ} (hL : 0 < L) (k : ℕ) :
    W L ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) / (L : ℚ) := by
  have hLQ : (1 : ℚ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hInv : 1 / (L : ℚ) ≤ 1 := by
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hLQ
  unfold W
  simpa only [div_eq_mul_inv, one_mul] using
    one_add_pow_le_linear (x := 1 / (L : ℚ)) (by positivity) hInv k

private theorem weight_product_ratio {D : Finset ℕ} (hD : ∀ p ∈ D, 0 < p) :
    (∏ p ∈ D, W p) = ((∏ p ∈ D, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ D, p : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hD p hp
  unfold W
  field_simp

private theorem no_two_of_small_rational_correction {A B L c : ℕ} {F : ℚ}
    (hB : 0 < B) (hFOne : 1 < F) (hFUpper : F ≤ 1 + (c : ℚ) / (L : ℚ))
    (hScale : 2 * c * B < L) : F * ((A : ℚ) / B) ≠ 2 := by
  intro hEq
  have hBQ : (0 : ℚ) < B := by exact_mod_cast hB
  have hLQ : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have hProductPos : (0 : ℚ) < F * ((A : ℚ) / B) := by rw [hEq]; norm_num
  have hAPos := pos_of_mul_pos_right hProductPos (zero_le_one.trans hFOne.le)
  have hPrefixLt : (A : ℚ) / B < 2 := by
    simpa only [one_mul, hEq] using mul_lt_mul_of_pos_right hFOne hAPos
  have hExactGap : (A : ℚ) / B + 1 / B ≤ 2 := by
    have hGap : A + 1 ≤ 2 * B := Nat.succ_le_of_lt (by
      exact_mod_cast (div_lt_iff₀ hBQ).mp hPrefixLt)
    rw [← add_div]
    exact (div_le_iff₀ hBQ).mpr (by exact_mod_cast hGap)
  have hMargin : 2 * (c : ℚ) / (L : ℚ) < 1 / B :=
    (div_lt_div_iff₀ hLQ hBQ).mpr (by exact_mod_cast (show 2 * c * B < 1 * L by simpa using hScale))
  have hExtra : ((c : ℚ) / (L : ℚ)) * ((A : ℚ) / B) ≤ 2 * (c : ℚ) / (L : ℚ) := calc
    _ ≤ ((c : ℚ) / (L : ℚ)) * 2 := mul_le_mul_of_nonneg_left hPrefixLt.le (by positivity)
    _ = _ := by ring
  apply (lt_irrefl (2 : ℚ))
  calc
    _ = F * ((A : ℚ) / B) := hEq.symm
    _ ≤ (1 + (c : ℚ) / (L : ℚ)) * ((A : ℚ) / B) :=
      mul_le_mul_of_nonneg_right hFUpper hAPos.le
    _ ≤ (A : ℚ) / B + 2 * (c : ℚ) / (L : ℚ) := by
      rw [add_mul, one_mul]
      exact add_le_add_right hExtra _
    _ < (A : ℚ) / B + 1 / B := add_lt_add_right hMargin _
    _ ≤ 2 := hExactGap

private theorem large_tail_abundance_factor_le_of_card {S : Finset ℕ} {m e L k : ℕ}
    (hL : 0 < L) (hCard : S.card ≤ k) (hTail : ∀ p ∈ S, L ≤ p)
    (hm : L ≤ 2 ^ m) (he : L ≤ 11 ^ e) :
    seedRatio m e * ∏ p ∈ S, W p ≤ 1 + ((2 : ℚ) ^ (2 + k) - 1) / (L : ℚ) := by
  have hW (p : ℕ) : 0 < W p := zero_lt_one.trans_le (weight_one p)
  have hSeedLe : seedRatio m e ≤ W L ^ 2 := by
    rw [pow_two]
    simpa only [W, seedRatio, Nat.cast_pow, Nat.cast_ofNat] using
      mul_le_mul (weight_at_floor hL hm) (weight_at_floor hL he) (hW (11 ^ e)).le (hW L).le
  calc
    _ ≤ W L ^ 2 * W L ^ k := mul_le_mul hSeedLe (tail_weights_le_pow hL hCard hTail)
      (Finset.prod_nonneg fun p _ => (hW p).le) (by positivity)
    _ = W L ^ (2 + k) := (pow_add _ _ _).symm
    _ ≤ _ := weight_pow_le_linear hL (2 + k)

/-- Four large tail primes and two large seed powers contribute only a bounded correction. -/
theorem large_tail_abundance_factor_le {S : Finset ℕ} {m e L : ℕ}
    (hL : 0 < L) (hCard : S.card ≤ 4) (hTail : ∀ p ∈ S, L ≤ p)
    (hm : L ≤ 2 ^ m) (he : L ≤ 11 ^ e) :
    seedRatio m e * ∏ p ∈ S, W p ≤ 1 + 63 / (L : ℚ) := by
  simpa only [show (2 : ℚ) ^ (2 + 4) - 1 = 63 by norm_num] using
    large_tail_abundance_factor_le_of_card hL hCard hTail hm he

private theorem no_abundance_balance_of_small_correction_of_ratio {P D : Finset ℕ}
    {m e A B N L c : ℕ} (hD : D ⊆ P) (hB : 0 < B)
    (hRatio : (∏ p ∈ D, W p) = (A : ℚ) / B) (hDen : B ≤ N)
    (hFactorBound : seedRatio m e * ∏ p ∈ P \ D, W p ≤ 1 + (c : ℚ) / (L : ℚ))
    (hScale : 2 * c * N < L) :
    seedRatio m e * ∏ p ∈ P, W p ≠ 2 := by
  intro hEq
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
  rw [hRatio] at hBalance
  exact no_two_of_small_rational_correction (c := c) hB hFactorOne hFactorBound
    ((Nat.mul_le_mul_left (2 * c) hDen).trans_lt hScale) hBalance

private theorem no_abundance_balance_of_small_correction {P D : Finset ℕ} {m e N L c : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P) (hDen : (∏ p ∈ D, p) ≤ N)
    (hFactorBound : seedRatio m e * ∏ p ∈ P \ D, W p ≤ 1 + (c : ℚ) / (L : ℚ))
    (hScale : 2 * c * N < L) :
    seedRatio m e * ∏ p ∈ P, W p ≠ 2 :=
  no_abundance_balance_of_small_correction_of_ratio hD
    (Finset.prod_pos fun p hp => hP p (hD hp))
    (weight_product_ratio fun p hp => hP p (hD hp)) hDen hFactorBound hScale

/-- A prefix has an integral numerator gap, which six small reciprocal corrections cannot fill. -/
theorem no_abundance_balance_of_large_tail {P D : Finset ℕ} {m e N L : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P) (hDen : (∏ p ∈ D, p) ≤ N)
    (hCard : (P \ D).card ≤ 4) (hTail : ∀ p ∈ P \ D, L ≤ p)
    (hm : L ≤ 2 ^ m) (he : L ≤ 11 ^ e) (hScale : 126 * N < L) :
    seedRatio m e * ∏ p ∈ P, W p ≠ 2 :=
  no_abundance_balance_of_small_correction (c := 63) hP hD hDen
    (large_tail_abundance_factor_le (show 0 < L by omega) hCard hTail hm he) hScale

/-- The same integral prefix gap excludes a tail of up to seven weights at the larger floor. -/
theorem no_abundance_balance_of_large_tail_at_seven {P D : Finset ℕ} {m e N L : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P) (hDen : (∏ p ∈ D, p) ≤ N)
    (hCard : (P \ D).card ≤ 7) (hTail : ∀ p ∈ P \ D, L ≤ p)
    (hm : L ≤ 2 ^ m) (he : L ≤ 11 ^ e) (hScale : 1022 * N < L) :
    seedRatio m e * ∏ p ∈ P, W p ≠ 2 := by
  refine no_abundance_balance_of_small_correction (c := 511) hP hD hDen ?_ hScale
  simpa only [Nat.cast_ofNat, show (2 : ℚ) ^ (2 + 7) - 1 = 511 by norm_num] using
    large_tail_abundance_factor_le_of_card (show 0 < L by omega) hCard hTail hm he

/-- The reduced denominator of the prefix product suffices for the integral gap. -/
theorem no_abundance_balance_of_large_tail_at_seven_reduced {P D : Finset ℕ}
    {m e N L : ℕ} (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P)
    (hDen : (∏ p ∈ D, W p).den ≤ N)
    (hCard : (P \ D).card ≤ 7) (hTail : ∀ p ∈ P \ D, L ≤ p)
    (hm : L ≤ 2 ^ m) (he : L ≤ 11 ^ e) (hScale : 1022 * N < L) :
    seedRatio m e * ∏ p ∈ P, W p ≠ 2 := by
  let R := ∏ p ∈ D, W p
  change R.den ≤ N at hDen
  have hR : 0 ≤ R := by
    dsimp only [R]
    rw [weight_product_ratio fun p hp => hP p (hD hp)]
    positivity
  have hNum : 0 ≤ R.num := Rat.num_nonneg.mpr hR
  have hCast : (R.num.toNat : ℚ) = (R.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg hNum)
  have hRatio : (∏ p ∈ D, W p) = (R.num.toNat : ℚ) / R.den := by
    rw [hCast]
    exact (Rat.num_div_den R).symm
  refine no_abundance_balance_of_small_correction_of_ratio (c := 511)
    hD R.den_pos hRatio hDen ?_ hScale
  simpa only [Nat.cast_ofNat, show (2 : ℚ) ^ (2 + 7) - 1 = 511 by norm_num] using
    large_tail_abundance_factor_le_of_card (show 0 < L by omega) hCard hTail hm he

/-- A divisor of the eleven seed can be folded into the exact rational prefix. -/
theorem no_abundance_balance_of_large_tail_folding_eleven {P D : Finset ℕ} {m e q N L : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hD : D ⊆ P) (hq : q ∈ P \ D)
    (hqEleven : q ∣ 1 + 11 ^ e) (hDen : (∏ p ∈ D, p) * 11 ^ e ≤ N)
    (hCard : (P \ insert q D).card ≤ 4) (hTail : ∀ p ∈ P \ insert q D, L ≤ p)
    (hm : L ≤ 2 ^ m) (hScale : 62 * N < L) :
    seedRatio m e * ∏ p ∈ P, W p ≠ 2 := by
  intro hEq
  obtain ⟨hqP, hqD⟩ := Finset.mem_sdiff.mp hq
  have hDP : insert q D ⊆ P := Finset.insert_subset hqP hD
  let A₀ := ∏ p ∈ D, (p + 1)
  let B₀ := ∏ p ∈ D, p
  let Y := (11 : ℕ) ^ e
  let A := A₀ * (q + 1) * ((1 + Y) / q)
  let B := B₀ * Y
  let T := P \ insert q D
  let F := (1 + 1 / (2 : ℚ) ^ m) * ∏ p ∈ T, W p
  have hB₀Pos : 0 < B₀ := Finset.prod_pos fun p hp => hP p (hD hp)
  have hYPos : 0 < Y := Nat.pow_pos (by decide)
  have hB : 0 < B := Nat.mul_pos hB₀Pos hYPos
  have hB₀Q : (0 : ℚ) < B₀ := by exact_mod_cast hB₀Pos
  have hYQ : (0 : ℚ) < Y := by exact_mod_cast hYPos
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hP q hqP
  have hPrefix : ∏ p ∈ D, W p = (A₀ : ℚ) / B₀ := weight_product_ratio fun p hp => hP p (hD hp)
  have hqWeight : W q = ((q : ℚ) + 1) / q := by
    unfold W
    field_simp
  have hYCast : (Y : ℚ) = (11 : ℚ) ^ e := by simp [Y]
  have heWeight : 1 + 1 / (11 : ℚ) ^ e = (1 + (Y : ℚ)) / Y := by
    rw [← hYCast]
    field_simp
    exact add_comm _ _
  have hqFactor : q * ((1 + Y) / q) = 1 + Y := Nat.mul_div_cancel' hqEleven
  have hqFactorQ := congrArg (Nat.cast : ℕ → ℚ) hqFactor
  push_cast at hqFactorQ
  have hFold : (1 + 1 / (11 : ℚ) ^ e) * W q * (∏ p ∈ D, W p) = (A : ℚ) / B := by
    rw [heWeight, hqWeight, hPrefix, ← hqFactorQ]
    dsimp only [A, B]
    push_cast
    field_simp [hYQ.ne', hqQ.ne', hB₀Q.ne']
  have hBalance : F * ((A : ℚ) / B) = 2 := calc
    _ = seedRatio m e * ∏ p ∈ P, W p := by
      rw [← hFold, seedRatio, ← Finset.prod_sdiff hDP, Finset.prod_insert hqD]
      dsimp only [F, T]
      ac_rfl
    _ = 2 := hEq
  have hTailOne : 1 ≤ ∏ p ∈ T, W p := Finset.one_le_prod fun p _ => weight_one p
  have hFactorOne : 1 < F := calc
    _ < 1 + 1 / (2 : ℚ) ^ m := lt_add_of_pos_right 1 (by positivity)
    _ ≤ F := by
      have hBinaryNonneg : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m := by positivity
      simpa only [F, mul_one] using mul_le_mul_of_nonneg_left hTailOne hBinaryNonneg
  have hL : 0 < L := by omega
  have hmWeight : 1 + 1 / (2 : ℚ) ^ m ≤ W L := by
    simpa only [W, Nat.cast_pow, Nat.cast_ofNat] using weight_at_floor hL hm
  have hFactorBound : F ≤ 1 + 31 / (L : ℚ) := calc
    _ ≤ W L * W L ^ 4 := mul_le_mul hmWeight (tail_weights_le_pow_four hL hCard hTail)
      (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)) (zero_le_one.trans (weight_one L))
    _ = W L ^ 5 := (mul_comm _ _).trans (pow_succ (W L) 4).symm
    _ ≤ _ := by
      simpa only [show (2 : ℚ) ^ 5 - 1 = 31 by norm_num] using weight_pow_le_linear hL 5
  exact no_two_of_small_rational_correction (c := 31) hB hFactorOne hFactorBound
    ((Nat.mul_le_mul_left 62 hDen).trans_lt hScale) hBalance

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

#print axioms large_tail_abundance_factor_le
#print axioms no_abundance_balance_of_large_tail
#print axioms no_abundance_balance_of_large_tail_at_seven
#print axioms no_abundance_balance_of_large_tail_at_seven_reduced
#print axioms no_abundance_balance_of_large_tail_folding_eleven
#print axioms core45_ten_small_product_le
#print axioms far_ten_small_with_large_tail_impossible

end OMA.Erdos1052Z11LargeTailAbundanceGap
