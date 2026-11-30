import Erdos1052Z11FarSixteenTwelveShort
import Erdos1052Z11ThreeSeedBlockTail
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11JointSuccessorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeSeedTail

open scoped BigOperators
open OMA.Erdos1052Z11JointSuccessorProduct (joint_successor_product_le)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSixteenTwelveShort (core45_far_twelve_short_with_binary_product_at_sixteen)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ThreeSeedBlockTail (three_seed_blocks_and_nonseed_partition_of_representatives)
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
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

set_option maxRecDepth 15000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5300

/-- Decomposition of the exterior set into a twelve-prime prefix, the
three seed representatives, and one prime supplied by a seed successor. -/
structure ThreeSeedTail (T : Finset ℕ) (m e : ℕ) where
  smallPrimes : Finset ℕ
  minusPrime : ℕ
  plusPrime : ℕ
  elevenPrime : ℕ
  nonseedPrime : ℕ
  minusCofactor : ℕ
  plusCofactor : ℕ
  elevenCofactor : ℕ
  minusScale : ℕ
  plusScale : ℕ
  prefix_subset : smallPrimes ⊆ T
  prefix_card : smallPrimes.card = 12
  prefix_bound : ∀ p ∈ smallPrimes, p < 10 ^ 502
  tail_eq : T \ smallPrimes = {nonseedPrime, minusPrime, plusPrime, elevenPrime}
  exterior_card : T.card = 16
  nonseed_prime : nonseedPrime.Prime
  minus_cofactor_pos : 0 < minusCofactor
  plus_cofactor_pos : 0 < plusCofactor
  eleven_cofactor_pos : 0 < elevenCofactor
  minus_scale_pos : 0 < minusScale
  plus_scale_pos : 0 < plusScale
  minus_scale_le : minusScale ≤ 5
  plus_scale_le : plusScale ≤ 5
  minus_eq : 2 ^ (m / 2) + 1 - 2 ^ ((m / 2 + 1) / 2) =
    minusPrime * (minusScale * minusCofactor)
  plus_eq : 2 ^ (m / 2) + 1 + 2 ^ ((m / 2 + 1) / 2) =
    plusPrime * (plusScale * plusCofactor)
  eleven_eq : 1 + 11 ^ e = 122 * elevenPrime * elevenCofactor
  cofactor_product_dvd : minusCofactor * plusCofactor * elevenCofactor ∣ ∏ p ∈ smallPrimes, p
  cofactor_product_le : minusCofactor * plusCofactor * elevenCofactor ≤ 10 ^ 806
  binary_prime_le : minusPrime ≤ 2 ^ (m / 2 + 1) ∧ plusPrime ≤ 2 ^ (m / 2 + 1)
  nonseed_binary_dvd : 2 ^ (m - 3054) ∣ nonseedPrime + 1
  eleven_weight_le : e ≤ padicValNat 11 (nonseedPrime + 1) +
    (padicValNat 11 (minusPrime + 1) + padicValNat 11 (plusPrime + 1) +
      padicValNat 11 (elevenPrime + 1)) + 857
  joint_successor_size :
    2 ^ (m - 382) * 11 ^ (e - (80 + (padicValNat 11 (minusPrime + 1) +
      padicValNat 11 (plusPrime + 1) + padicValNat 11 (elevenPrime + 1)))) ≤
      (nonseedPrime + 1) * (2 ^ 12 * 10 ^ 806)
  nonseed_source : ∃ p ∈ ({minusPrime, plusPrime, elevenPrime} : Finset ℕ),
    nonseedPrime ∣ p + 1 ∧ nonseedPrime + 1 ≤ p

/-- The filtered binary prefix product forces one representative of each
Sophie block throughout the whole binary range for the two far cores. -/
theorem core45_far_three_seed_tail_at_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → Nonempty (ThreeSeedTail T (padicValNat 2 n) (n.factorization 11)) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → Nonempty (ThreeSeedTail T m e)
  intro hCount
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨U, hU, hUCard, hUSmall, hU2, hU11, hUProd, hUBinary⟩ :=
    core45_far_twelve_short_with_binary_product_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  change U ⊆ T at hU
  have hTail : (T \ U).card ≤ 4 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 12
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨r, hr, _, hrNoX, hrNoY, _⟩ :=
    nonseed_after_prefix_of_budget (k := 4) (L := 1) hP E hm4 he4 hb hCP hU hTail hU2
      ((by decide : 379 + 2672 + 4 < 5006).trans_le hmLo) (by decide)
  change r ∈ T \ U at hr
  obtain ⟨a, d, hXProd, haLo, hdLo, haHi, hdHi, hMinus, hPlus⟩ :=
    normalized_sophie_binary_blocks hsOdd hsLo
  rw [hmEq] at hXProd
  change X = a * d at hXProd
  let V := U.filter (fun p => p ∣ X)
  change (∏ p ∈ V, p) ≤ 10 ^ 749 at hUBinary
  have hAThreshold : 5 * (∏ p ∈ V, p) < 2 ^ (s - 1) :=
    (Nat.mul_le_mul_left 5 hUBinary).trans_lt
      ((by decide +kernel : 5 * 10 ^ 749 < (2 : ℕ) ^ 2502).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  have haLarge : (∏ p ∈ V, p) < a := Nat.lt_of_mul_lt_mul_left (hAThreshold.trans_le haLo)
  have hdLarge : (∏ p ∈ V, p) < d := Nat.lt_of_mul_lt_mul_left (hAThreshold.trans_le hdLo)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hYMul : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYLarge : (∏ p ∈ U, p) < Y := by
    apply Nat.lt_of_mul_lt_mul_left (a := 122)
    rw [hYMul]
    exact (Nat.mul_le_mul_left 122 hUProd).trans_lt
      (((by decide +kernel : 122 * 10 ^ 806 < (11 : ℕ) ^ 838).trans_le
        (Nat.pow_le_pow_right (by decide) heLo)).trans_le (Nat.le_add_left _ _))
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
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
  have hXV : X ∣ ∏ p ∈ T, p := by
    rw [hXProd]
    exact (dvd_mul_right (a * d) Y).trans hDiv
  have hV : V ⊆ T := (Finset.filter_subset _ _).trans hU
  have hRep {A : ℕ} (hAX : A ∣ X) (hLarge : (∏ p ∈ V, p) < A) :
      ∃ p ∈ T \ U, p ∣ A := by
    obtain ⟨p, hp, hpA⟩ := exists_factor_outside_prefix hV hPrime (hAX.trans hXV) hLarge
    exact ⟨p, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, fun hpU =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpU, hpA.trans hAX⟩)⟩, hpA⟩
  have haX : a ∣ X := hXProd.symm ▸ dvd_mul_right a d
  have hdX : d ∣ X := hXProd.symm ▸ dvd_mul_left d a
  have hyRep := exists_factor_outside_prefix hU hPrime ((dvd_mul_left Y (a * d)).trans hDiv) hYLarge
  obtain ⟨u, hu, v, hv, c, hc, da, dd, dc, haEq, hdEq, hcEq, _, _, _, hTailSet, hTailSum, hDCofactors⟩ :=
    three_seed_blocks_and_nonseed_partition_of_representatives hU hPrime hTail hr hNo hDiv
      (hRep haX haLarge) (hRep hdX hdLarge) hyRep
  have hFour : (T \ U).card = 4 := by simpa using hTailSum (fun _ => 1)
  have hExact : T.card = 16 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard] at hFour
    omega
  have huInfo := hP u (hOutP hu)
  have hvInfo := hP v (hOutP hv)
  have hcInfo := hP c (hOutP hc)
  have huDiv : u ∣ a := ⟨da, haEq⟩
  have hvDiv : v ∣ d := ⟨dd, hdEq⟩
  have hcDiv : c ∣ Y := ⟨dc, hcEq⟩
  have hu2 := binary_weight_of_even_seed huInfo.1 huInfo.2 (by omega : m % 2 = 0)
    (huDiv.trans (haX.trans hXDiv))
  have hv2 := binary_weight_of_even_seed hvInfo.1 hvInfo.2 (by omega : m % 2 = 0)
    (hvDiv.trans (hdX.trans hXDiv))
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
  have hPower2 : (2 : ℕ) ^ (m - 3054) ∣ r + 1 := two_pow_dvd_of_binary_weight hr2
  have hNPos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hPrime p (hU hp)).pos
  have hDCap : da * dd * dc ≤ 10 ^ 806 := (Nat.le_of_dvd hNPos hDCofactors).trans hUProd
  have hDPos {A p f : ℕ} (hA : 0 < A) (hEq : A = p * f) : 0 < f := by
    rw [hEq] at hA
    exact Nat.pos_of_mul_pos_left hA
  obtain ⟨j, hj, hjPos, hFMinus⟩ := hMinus
  obtain ⟨k, hk, hkPos, hFPlus⟩ := hPlus
  let w₁₁ (p : ℕ) := padicValNat 11 (p + 1)
  have hC11 : (∑ p ∈ C, w₁₁ p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hV11 : e = ∑ p ∈ P, w₁₁ p := core45_eleven_weight_eq hP E hm4 he4
  rw [← Finset.sum_sdiff hCP] at hV11
  change e = (∑ p ∈ T, w₁₁ p) + (∑ p ∈ C, w₁₁ p) at hV11
  rw [← Finset.sum_sdiff hU, hTailSum w₁₁] at hV11
  have hr11 : e ≤ w₁₁ r + (w₁₁ u + w₁₁ v + w₁₁ c) + 857 := by
    change (∑ p ∈ U, w₁₁ p) ≤ 777 at hU11
    omega
  have hBinarySum : m - 382 ≤ w₂ r + ∑ p ∈ U, w₂ p := by
    change w₂ u = 1 at hu2
    change w₂ v = 1 at hv2
    change w₂ c = 1 at hc2
    omega
  have hElevenSum : e - (80 + (w₁₁ u + w₁₁ v + w₁₁ c)) ≤ w₁₁ r + ∑ p ∈ U, w₁₁ p := by
    omega
  have hJointSize := joint_successor_product_le (fun p hp => (hPrime p (hU hp)).pos)
    hUCard hUProd hBinarySum hElevenSum
  have hRSmall : 10 ^ 502 < r + 1 :=
    ((by decide +kernel : (10 : ℕ) ^ 502 < 2 ^ 1952).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans_le
      (Nat.le_of_dvd (Nat.succ_pos r) hPower2)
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
  rw [hTailSet, Finset.mem_insert] at hzOut
  have hzSeed : z ∈ ({u, v, c} : Finset ℕ) :=
    hzOut.resolve_left (fun heq => by omega)
  refine ⟨{
    smallPrimes := U
    minusPrime := u
    plusPrime := v
    elevenPrime := c
    nonseedPrime := r
    minusCofactor := da
    plusCofactor := dd
    elevenCofactor := dc
    minusScale := j
    plusScale := k
    prefix_subset := hU
    prefix_card := hUCard
    prefix_bound := hUSmall
    tail_eq := hTailSet
    exterior_card := hExact
    nonseed_prime := hrInfo.1
    minus_cofactor_pos := hDPos (Nat.zero_lt_of_lt haLarge) haEq
    plus_cofactor_pos := hDPos (Nat.zero_lt_of_lt hdLarge) hdEq
    eleven_cofactor_pos := hDPos (Nat.zero_lt_of_lt hYLarge) hcEq
    minus_scale_pos := hjPos
    plus_scale_pos := hkPos
    minus_scale_le := hj
    plus_scale_le := hk
    minus_eq := by change 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = _; rw [hFMinus, haEq]; ac_rfl
    plus_eq := by change 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = _; rw [hFPlus, hdEq]; ac_rfl
    eleven_eq := by rw [← hYMul, hcEq]; ac_rfl
    cofactor_product_dvd := hDCofactors
    cofactor_product_le := hDCap
    binary_prime_le := ⟨(Nat.le_of_dvd (Nat.zero_lt_of_lt haLarge) huDiv).trans haHi,
      (Nat.le_of_dvd (Nat.zero_lt_of_lt hdLarge) hvDiv).trans hdHi⟩
    nonseed_binary_dvd := hPower2
    eleven_weight_le := hr11
    joint_successor_size := hJointSize
    nonseed_source := ⟨z, hzSeed, hzDiv, hzLo⟩
  }⟩

end OMA.Erdos1052Z11FarThreeSeedTail
