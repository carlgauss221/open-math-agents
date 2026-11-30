import Erdos1052Z11NearSixteenTwelveWithClose
import Erdos1052Z11NearSixteenRelativeSeedBound
import Erdos1052Z11ThreeSeedBlockTail
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11JointSuccessorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearThreeSeedTail

open scoped BigOperators
open OMA.Erdos1052Z11JointSuccessorProduct (joint_successor_product_le_of_bound)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_not_dvd_even_seed)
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
structure NearThreeSeedTail (T : Finset ℕ) (m e : ℕ) where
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
  prefix_bound : ∀ p ∈ smallPrimes, p < 10 ^ 535
  prefix_pos : ∀ p ∈ smallPrimes, 0 < p
  prefix_product_le : (∏ p ∈ smallPrimes, p) ≤ 10 ^ 872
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
  cofactor_product_le : minusCofactor * plusCofactor * elevenCofactor ≤ 10 ^ 853
  binary_prime_le : minusPrime ≤ 2 ^ (m / 2 + 1) ∧ plusPrime ≤ 2 ^ (m / 2 + 1)
  nonseed_binary_weight : m - 3273 ≤ padicValNat 2 (nonseedPrime + 1)
  nonseed_binary_dvd : 2 ^ (m - 3273) ∣ nonseedPrime + 1
  binary_weight_sum : m - 382 ≤ padicValNat 2 (nonseedPrime + 1) +
    ∑ p ∈ smallPrimes, padicValNat 2 (p + 1)
  eleven_weight_sum : e - (80 + (padicValNat 11 (minusPrime + 1) +
    padicValNat 11 (plusPrime + 1) + padicValNat 11 (elevenPrime + 1))) ≤
      padicValNat 11 (nonseedPrime + 1) + ∑ p ∈ smallPrimes, padicValNat 11 (p + 1)
  eleven_weight_le : e ≤ padicValNat 11 (nonseedPrime + 1) +
    (padicValNat 11 (minusPrime + 1) + padicValNat 11 (plusPrime + 1) +
      padicValNat 11 (elevenPrime + 1)) + 921
  joint_successor_size :
    2 ^ (m - 382) * 11 ^ (e - (80 + (padicValNat 11 (minusPrime + 1) +
      padicValNat 11 (plusPrime + 1) + padicValNat 11 (elevenPrime + 1)))) ≤
      (nonseedPrime + 1) * (2 ^ 12 * 10 ^ 872)
  nonseed_source : ∃ p ∈ ({minusPrime, plusPrime, elevenPrime} : Finset ℕ),
    nonseedPrime ∣ p + 1 ∧ nonseedPrime + 1 ≤ p

/-- A close-profile prefix leaves one prime per seed block and a single
nonseed exterior. The close prime divides none of the three cofactors. -/
theorem core45_near_three_seed_tail_at_sixteen {n b c : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (hm5700 : 5700 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → U ⊆ T → c ∈ U → U.card = 12 → (∀ p ∈ U, p < 10 ^ 535) →
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2891 →
      (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 841 →
      (∏ p ∈ U, p) ≤ 10 ^ 872 → (∏ p ∈ U.erase c, p) ≤ 10 ^ 853 →
      Nonempty (NearThreeSeedTail T (padicValNat 2 n) (n.factorization 11)) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → U ⊆ T → c ∈ U → U.card = 12 → (∀ p ∈ U, p < 10 ^ 535) →
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2891 →
    (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 841 →
    (∏ p ∈ U, p) ≤ 10 ^ 872 → (∏ p ∈ U.erase c, p) ≤ 10 ^ 853 →
    Nonempty (NearThreeSeedTail T m e)
  intro hCount hU hcU hUCard hUSmall hU2 hU11 hUProd hUErase
  change 5700 ≤ m at hm5700
  have heLo : 838 ≤ e :=
    core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hTail : (T \ U).card ≤ 4 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 12
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨r, hr, _, hrNoX, hrNoY, _⟩ :=
    nonseed_after_prefix_of_budget (k := 4) (L := 1) hP E hm4 he4 hb hCP hU hTail hU2
      ((by decide : 379 + 2891 + 4 < 5700).trans_le hm5700) (by decide)
  change r ∈ T \ U at hr
  obtain ⟨a, d, hXProd, haLo, hdLo, haHi, hdHi, hMinus, hPlus⟩ :=
    normalized_sophie_binary_blocks hsOdd hsLo
  rw [hmEq] at hXProd
  change X = a * d at hXProd
  let V := U.erase c
  change (∏ p ∈ V, p) ≤ 10 ^ 853 at hUErase
  have hAThreshold : 5 * (∏ p ∈ V, p) < 2 ^ (s - 1) :=
    (Nat.mul_le_mul_left 5 hUErase).trans_lt
      ((by decide +kernel : 5 * 10 ^ 853 < (2 : ℕ) ^ 2849).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  have haLarge : (∏ p ∈ V, p) < a := Nat.lt_of_mul_lt_mul_left (hAThreshold.trans_le haLo)
  have hdLarge : (∏ p ∈ V, p) < d := Nat.lt_of_mul_lt_mul_left (hAThreshold.trans_le hdLo)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hYMul : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYLarge : (∏ p ∈ V, p) < Y := by
    apply Nat.lt_of_mul_lt_mul_left (a := 122)
    rw [hYMul]
    exact (Nat.mul_le_mul_left 122 hUErase).trans_lt
      (((by decide +kernel : 122 * 10 ^ 853 < (11 : ℕ) ^ 838).trans_le
        (Nat.pow_le_pow_right (by decide) heLo)).trans_le (Nat.le_add_left _ _))
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hOutP : T \ U ⊆ P := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hNotDvdBlocks {p : ℕ} (hp : p.Prime) (hpNoX : ¬ p ∣ 2 ^ m + 1)
      (hpNoY : ¬ p ∣ 1 + 11 ^ e) : ¬ p ∣ a * d * Y := by
    intro hpDiv
    rcases hp.dvd_mul.mp hpDiv with hX | hY
    · exact hpNoX ((hXProd ▸ hX).trans hXDiv)
    · exact hpNoY (hY.trans hYDiv)
  have hrNo := hNotDvdBlocks (hPrime r (Finset.mem_sdiff.mp hr).1) hrNoX hrNoY
  have hcPrime := hPrime c (hU hcU)
  obtain ⟨hcNoX, hcNoY⟩ := close_prime_not_dvd_even_seed hc hm4 he4
  have hcNo := hNotDvdBlocks hcPrime hcNoX hcNoY
  have hDiv : a * d * Y ∣ ∏ p ∈ T, p := by
    rw [← hXProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hV : V ⊆ T := (Finset.erase_subset c U).trans hU
  have hRep {A : ℕ} (hA : A ∣ a * d * Y) (hLarge : (∏ p ∈ V, p) < A) :
      ∃ p ∈ T \ U, p ∣ A := by
    obtain ⟨p, hp, hpA⟩ := exists_factor_outside_prefix hV hPrime (hA.trans hDiv) hLarge
    refine ⟨p, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, ?_⟩, hpA⟩
    intro hpU
    have hpNe : p ≠ c := fun hEq => hcNo (hEq ▸ hpA.trans hA)
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_erase.mpr ⟨hpNe, hpU⟩)
  have haX : a ∣ X := hXProd.symm ▸ dvd_mul_right a d
  have hdX : d ∣ X := hXProd.symm ▸ dvd_mul_left d a
  have hAB : a * d ∣ a * d * Y := dvd_mul_right _ _
  obtain ⟨u, hu, v, hv, y, hy, da, dd, dc, haEq, hdEq, hyEq, _, _, _, hTailSet,
    hTailSum, hDCofactors⟩ :=
    three_seed_blocks_and_nonseed_partition_of_representatives hU hPrime hTail hr hrNo hDiv
      (hRep ((dvd_mul_right a d).trans hAB) haLarge)
      (hRep ((dvd_mul_left d a).trans hAB) hdLarge)
      (hRep (dvd_mul_left Y (a * d)) hYLarge)
  have hFour : (T \ U).card = 4 := by simpa using hTailSum (fun _ => 1)
  have hExact : T.card = 16 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard] at hFour
    omega
  have huInfo := hP u (hOutP hu)
  have hvInfo := hP v (hOutP hv)
  have hyInfo := hP y (hOutP hy)
  have huDiv : u ∣ a := ⟨da, haEq⟩
  have hvDiv : v ∣ d := ⟨dd, hdEq⟩
  have hyDiv : y ∣ Y := ⟨dc, hyEq⟩
  have hu2 := binary_weight_of_even_seed huInfo.1 huInfo.2 (by omega : m % 2 = 0)
    (huDiv.trans (haX.trans hXDiv))
  have hv2 := binary_weight_of_even_seed hvInfo.1 hvInfo.2 (by omega : m % 2 = 0)
    (hvDiv.trans (hdX.trans hXDiv))
  have hy2 := binary_weight_of_even_seed hyInfo.1 hyInfo.2 (by omega : e % 2 = 0)
    (by simpa only [Nat.add_comm] using hyDiv.trans hYDiv : y ∣ 11 ^ e + 1)
  let w₂ (p : ℕ) := padicValNat 2 (p + 1)
  have hV2 : m = (∑ p ∈ T, w₂ p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff hU, hTailSum w₂] at hV2
  have hr2 : m - 3273 ≤ w₂ r := by
    change (∑ p ∈ U, w₂ p) ≤ 2891 at hU2
    change w₂ u = 1 at hu2
    change w₂ v = 1 at hv2
    change w₂ y = 1 at hy2
    omega
  have hPower2 : (2 : ℕ) ^ (m - 3273) ∣ r + 1 := two_pow_dvd_of_binary_weight hr2
  have hCofactorsDvdBlocks : da * dd * dc ∣ a * d * Y := by
    rw [haEq, hdEq, hyEq]
    exact Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_mul_left da u) (dvd_mul_left dd v)) (dvd_mul_left dc y)
  have hCofactorsCoprime : c.Coprime (da * dd * dc) :=
    hcPrime.coprime_iff_not_dvd.mpr (fun hdvd => hcNo (hdvd.trans hCofactorsDvdBlocks))
  have hDvdV : da * dd * dc ∣ ∏ p ∈ V, p := by
    apply hCofactorsCoprime.symm.dvd_of_dvd_mul_left
    rw [show V = U.erase c from rfl, Finset.mul_prod_erase U (fun p : ℕ => p) hcU]
    exact hDCofactors
  have hVPos : 0 < ∏ p ∈ V, p :=
    Finset.prod_pos fun p hp => (hPrime p (hV hp)).pos
  have hDCap : da * dd * dc ≤ 10 ^ 853 := (Nat.le_of_dvd hVPos hDvdV).trans hUErase
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p := (hPrime p (hU hp)).pos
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
  have hr11 : e ≤ w₁₁ r + (w₁₁ u + w₁₁ v + w₁₁ y) + 921 := by
    change (∑ p ∈ U, w₁₁ p) ≤ 841 at hU11
    omega
  have hBinarySum : m - 382 ≤ w₂ r + ∑ p ∈ U, w₂ p := by
    change w₂ u = 1 at hu2
    change w₂ v = 1 at hv2
    change w₂ y = 1 at hy2
    omega
  have hElevenSum : e - (80 + (w₁₁ u + w₁₁ v + w₁₁ y)) ≤ w₁₁ r + ∑ p ∈ U, w₁₁ p := by
    omega
  have hJointSize := joint_successor_product_le_of_bound hUPos hUProd hBinarySum hElevenSum
  have hRSmall : 10 ^ 535 < r + 1 :=
    ((by decide +kernel : (10 : ℕ) ^ 535 < 2 ^ 2427).trans_le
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
  have hCsmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 535 := by
    decide +kernel
  have hzT : z ∈ T := Finset.mem_sdiff.mpr ⟨hzP, fun hzC =>
    ((hCsmall b hb z hzC).trans hRSmall).not_ge hzLo⟩
  have hzOut : z ∈ T \ U := Finset.mem_sdiff.mpr ⟨hzT, fun hzU =>
    ((hUSmall z hzU).trans hRSmall).not_ge hzLo⟩
  rw [hTailSet, Finset.mem_insert] at hzOut
  have hzSeed : z ∈ ({u, v, y} : Finset ℕ) :=
    hzOut.resolve_left (fun heq => by omega)
  refine ⟨{
    smallPrimes := U
    minusPrime := u
    plusPrime := v
    elevenPrime := y
    nonseedPrime := r
    minusCofactor := da
    plusCofactor := dd
    elevenCofactor := dc
    minusScale := j
    plusScale := k
    prefix_subset := hU
    prefix_card := hUCard
    prefix_bound := hUSmall
    prefix_pos := hUPos
    prefix_product_le := hUProd
    tail_eq := hTailSet
    exterior_card := hExact
    nonseed_prime := hrInfo.1
    minus_cofactor_pos := hDPos (Nat.zero_lt_of_lt haLarge) haEq
    plus_cofactor_pos := hDPos (Nat.zero_lt_of_lt hdLarge) hdEq
    eleven_cofactor_pos := hDPos (Nat.zero_lt_of_lt hYLarge) hyEq
    minus_scale_pos := hjPos
    plus_scale_pos := hkPos
    minus_scale_le := hj
    plus_scale_le := hk
    minus_eq := by change 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = _; rw [hFMinus, haEq]; ac_rfl
    plus_eq := by change 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = _; rw [hFPlus, hdEq]; ac_rfl
    eleven_eq := by rw [← hYMul, hyEq]; ac_rfl
    cofactor_product_dvd := hDCofactors
    cofactor_product_le := hDCap
    binary_prime_le := ⟨(Nat.le_of_dvd (Nat.zero_lt_of_lt haLarge) huDiv).trans haHi,
      (Nat.le_of_dvd (Nat.zero_lt_of_lt hdLarge) hvDiv).trans hdHi⟩
    nonseed_binary_weight := hr2
    nonseed_binary_dvd := hPower2
    binary_weight_sum := hBinarySum
    eleven_weight_sum := hElevenSum
    eleven_weight_le := hr11
    joint_successor_size := by simpa only [hUCard] using hJointSize
    nonseed_source := ⟨z, hzSeed, hzDiv, hzLo⟩
  }⟩

#print axioms core45_near_three_seed_tail_at_sixteen

end OMA.Erdos1052Z11NearThreeSeedTail
