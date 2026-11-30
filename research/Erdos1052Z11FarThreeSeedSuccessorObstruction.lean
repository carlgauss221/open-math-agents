import Erdos1052Z11FarSixteenTwelveShort
import Erdos1052Z11ThreeSeedBlockTail
import Erdos1052Z11FarElevenWeightBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeSeedSuccessorObstruction

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSixteenTwelveShort (core45_far_twelve_short_at_sixteen)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11ThreeSeedBlockTail (three_seed_blocks_and_nonseed_partition_with_cofactor_product)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 15000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5300

/-- Upper bound on the sum of the eleven successor valuations of the
three seed-prime representatives. The cofactors have one common budget. -/
def SeedSuccessorElevenBudget (s e B : ℕ) : Prop :=
  ∀ (u v c da dd dc j k : ℕ),
    0 < da → 0 < dd → 0 < dc → da * dd * dc ≤ 10 ^ 806 →
    0 < j → j ≤ 5 → 0 < k → k ≤ 5 →
    2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * (j * da) →
    2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * (k * dd) →
    1 + 11 ^ e = 122 * c * dc →
    padicValNat 11 (u + 1) + padicValNat 11 (v + 1) + padicValNat 11 (c + 1) ≤ B

/-- In a saturated three-block tail, a joint valuation bound on the seed
primes makes the remaining prime too large to have a supplier. -/
theorem core45_far_sixteen_no_balance_of_eleven_budget {n b B : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hmLo : 8850 ≤ padicValNat 2 n)
    (hBinaryPower : 11 ^ (B + 858) ≤ (2 : ℕ) ^ (padicValNat 2 n - 3054))
    (hBudget : SeedSuccessorElevenBudget (padicValNat 2 n / 2) (n.factorization 11) B) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  change T.card ≤ 16 → False
  intro hCount
  change 8850 ≤ m at hmLo
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hsLo : 4425 ≤ s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨U, hU, hUCard, hUSmall, hU2, hU11, hUProd⟩ :=
    core45_far_twelve_short_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  change U ⊆ T at hU
  have hTail : (T \ U).card ≤ 4 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 12
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨r, hr, _, hrNoX, hrNoY, _⟩ :=
    nonseed_after_prefix_of_budget (k := 4) (L := 1) hP E hm4 he4 hb hCP hU hTail hU2
      ((by decide : 379 + 2672 + 4 < 8850).trans_le hmLo) (by decide)
  change r ∈ T \ U at hr
  obtain ⟨a, d, hXProd, haLo, hdLo, haHi, hdHi, hMinus, hPlus⟩ :=
    normalized_sophie_binary_blocks hsOdd (by omega : 2503 ≤ s)
  rw [hmEq] at hXProd
  let N := ∏ p ∈ U, p
  let Y := (1 + 11 ^ e) / 122
  have hAThreshold : 5 * N < 2 ^ (s - 1) := (Nat.mul_le_mul_left 5 hUProd).trans_lt
    ((by decide +kernel : 5 * 10 ^ 806 < (2 : ℕ) ^ 4000).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  have haLarge : N < a := Nat.lt_of_mul_lt_mul_left (hAThreshold.trans_le haLo)
  have hdLarge : N < d := Nat.lt_of_mul_lt_mul_left (hAThreshold.trans_le hdLo)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hYMul : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYLarge : N < Y := by
    apply Nat.lt_of_mul_lt_mul_left (a := 122)
    rw [hYMul]
    exact (Nat.mul_le_mul_left 122 hUProd).trans_lt
      (((by decide +kernel : 122 * 10 ^ 806 < (11 : ℕ) ^ 838).trans_le
        (Nat.pow_le_pow_right (by decide) heLo)).trans_le (Nat.le_add_left _ _))
  have hXDiv : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hOutP : T \ U ⊆ P := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hNo : ¬ r ∣ a * d * Y := by
    have hrPrime := hPrime r (Finset.mem_sdiff.mp hr).1
    intro hrDiv
    rcases hrPrime.dvd_mul.mp hrDiv with hX | hY
    · exact hrNoX ((hXProd ▸ hX).trans hXDiv)
    · exact hrNoY (hY.trans hYDiv)
  have hDiv : a * d * Y ∣ ∏ p ∈ T, p := by
    rw [← hXProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨u, hu, v, hv, c, hc, da, dd, dc, haEq, hdEq, hcEq, hda, hdd, hdc, hTailSet, hTailSum, hDCofactors⟩ :=
    three_seed_blocks_and_nonseed_partition_with_cofactor_product hU hPrime hTail hr hNo hDiv haLarge hdLarge hYLarge
  have huInfo := hP u (hOutP hu)
  have hvInfo := hP v (hOutP hv)
  have hcInfo := hP c (hOutP hc)
  have huDiv : u ∣ a := ⟨da, haEq⟩
  have hvDiv : v ∣ d := ⟨dd, hdEq⟩
  have hcDiv : c ∣ Y := ⟨dc, hcEq⟩
  have huRaw := huDiv.trans ((dvd_mul_right a d).trans (hXProd ▸ hXDiv))
  have hvRaw := hvDiv.trans ((dvd_mul_left d a).trans (hXProd ▸ hXDiv))
  have hu2 := binary_weight_of_even_seed huInfo.1 huInfo.2 (by omega : m % 2 = 0) huRaw
  have hv2 := binary_weight_of_even_seed hvInfo.1 hvInfo.2 (by omega : m % 2 = 0) hvRaw
  have hc2 := binary_weight_of_even_seed hcInfo.1 hcInfo.2 (by omega : e % 2 = 0)
    (by simpa only [Nat.add_comm] using hcDiv.trans hYDiv : c ∣ 11 ^ e + 1)
  let w₂ (p : ℕ) := padicValNat 2 (p + 1)
  have hV2 : m = (∑ p ∈ T, w₂ p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff hU, hTailSum w₂] at hV2
  have hr2 : m - 3054 ≤ w₂ r := by
    change (∑ p ∈ U, w₂ p) ≤ 2672 at hU2
    change w₂ u = 1 at hu2
    change w₂ v = 1 at hv2
    change w₂ c = 1 at hc2
    omega
  have hNPos : 0 < N := Finset.prod_pos fun p hp => (hPrime p (hU hp)).pos
  have hDPos {a p d : ℕ} (ha : N < a) (hEq : a = p * d) : 0 < d := by
    have haPos : 0 < a := Nat.zero_lt_of_lt ha
    rw [hEq] at haPos
    exact Nat.pos_of_mul_pos_left haPos
  obtain ⟨j, hj, hjPos, hFMinus⟩ := hMinus
  obtain ⟨k, hk, hkPos, hFPlus⟩ := hPlus
  have hDCap : da * dd * dc ≤ 10 ^ 806 := (Nat.le_of_dvd hNPos hDCofactors).trans hUProd
  have hOther : padicValNat 11 (u + 1) + padicValNat 11 (v + 1) + padicValNat 11 (c + 1) ≤ B :=
    hBudget u v c da dd dc j k (hDPos haLarge haEq) (hDPos hdLarge hdEq) (hDPos hYLarge hcEq)
      hDCap hjPos hj hkPos hk (by rw [hFMinus, haEq]; ac_rfl) (by rw [hFPlus, hdEq]; ac_rfl)
      (by rw [← hYMul, hcEq]; ac_rfl)
  let w₁₁ (p : ℕ) := padicValNat 11 (p + 1)
  have hC11 : (∑ p ∈ C, w₁₁ p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hV11 : e = ∑ p ∈ P, w₁₁ p := core45_eleven_weight_eq hP E hm4 he4
  rw [← Finset.sum_sdiff hCP] at hV11
  change e = (∑ p ∈ T, w₁₁ p) + (∑ p ∈ C, w₁₁ p) at hV11
  rw [← Finset.sum_sdiff hU, hTailSum w₁₁] at hV11
  have hr11 : e - (B + 857) ≤ w₁₁ r := by
    change (∑ p ∈ U, w₁₁ p) ≤ 777 at hU11
    change w₁₁ u + w₁₁ v + w₁₁ c ≤ B at hOther
    omega
  have hPower2 : (2 : ℕ) ^ (m - 3054) ∣ r + 1 := two_pow_dvd_of_binary_weight hr2
  have hPower11 : 11 ^ (e - (B + 857)) ∣ r + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero r)).2 hr11
  have hRBin : 2 ^ (s + 1) < r + 1 :=
    (Nat.pow_lt_pow_right (by decide) (by dsimp only [s]; omega)).trans_le
      (Nat.le_of_dvd (Nat.succ_pos r) hPower2)
  have hRProd : (2 : ℕ) ^ (m - 3054) * 11 ^ (e - (B + 857)) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r)
      (((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd hPower2 hPower11)
  have hREleven : 1 + 11 ^ e < r + 1 := calc
    _ < (11 : ℕ) ^ (e + 1) := by
      rw [pow_succ]
      have hPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
      omega
    _ ≤ 11 ^ (B + 858 + (e - (B + 857))) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 11 ^ (B + 858) * 11 ^ (e - (B + 857)) := pow_add _ _ _
    _ ≤ 2 ^ (m - 3054) * 11 ^ (e - (B + 857)) := Nat.mul_le_mul_right _ hBinaryPower
    _ ≤ _ := hRProd
  have hRSmall : 10 ^ 502 < r + 1 :=
    ((by decide +kernel : (10 : ℕ) ^ 502 ≤ (11 : ℕ) ^ 838).trans
      ((Nat.pow_le_pow_right (by decide) heLo).trans (Nat.le_add_left _ _))).trans_lt hREleven
  have hrP := hOutP hr
  have hrInfo := hP r hrP
  have hrDivE : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hrP).mul_left _
  have hIntoSuccessors := (hrInfo.1.dvd_mul.mp hrDivE).resolve_left fun hd =>
    (hrInfo.1.dvd_mul.mp hd).elim hrNoX hrNoY
  obtain ⟨z, hzP, hzDiv⟩ := (hrInfo.1.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hIntoSuccessors
  have hzGe := two_mul_le hrInfo.1 hrInfo.2 (hP z hzP).1 (hP z hzP).2 hzDiv
  have hzLo : r + 1 ≤ z := by have := hrInfo.1.two_le; omega
  have hCsmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 502 := by
    decide +kernel
  have hzT : z ∈ T := Finset.mem_sdiff.mpr ⟨hzP, fun hzC =>
    ((hCsmall b hb z hzC).trans hRSmall).not_ge hzLo⟩
  have hzOut : z ∈ T \ U := Finset.mem_sdiff.mpr ⟨hzT, fun hzU =>
    ((hUSmall z hzU).trans hRSmall).not_ge hzLo⟩
  rw [hTailSet] at hzOut
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzOut
  rcases hzOut with rfl | rfl | rfl | rfl
  · omega
  · exact hRBin.not_ge (hzLo.trans ((Nat.le_of_dvd (Nat.zero_lt_of_lt haLarge) huDiv).trans haHi))
  · exact hRBin.not_ge (hzLo.trans ((Nat.le_of_dvd (Nat.zero_lt_of_lt hdLarge) hvDiv).trans hdHi))
  · exact hREleven.not_ge (hzLo.trans ((Nat.le_of_dvd (Nat.zero_lt_of_lt hYLarge) hcDiv).trans
      (Nat.div_le_self _ _)))

end OMA.Erdos1052Z11FarThreeSeedSuccessorObstruction
