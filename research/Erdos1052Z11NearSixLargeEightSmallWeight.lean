import Erdos1052Z11NearSixLargeSevenSmallWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixLargeEightSmallWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixLargeSevenSmallWeight
  (NearSixthCataloguedSuccessor core45_near_six_large_seven_small_weight_with_catalog_and_ratio)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthTable)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearExactTenCountBalance (raw_products_lt_two_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio seedRatio_le seedRatio_nonneg)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

private theorem ratio_lt_limit_of_lowerThreshold {R : ℕ × ℕ} {H : ℕ}
    (hDen : 0 < R.2) (hRaw : R.1 < 2 * R.2) (hThreshold : lowerThreshold R ≤ H) :
    (R.1 : ℚ) / R.2 < 2 * ((H : ℚ) + 1) / ((H : ℚ) + 2) := by
  let d := 2 * R.2 - R.1
  have hd : 0 < d := Nat.sub_pos_of_lt hRaw
  have hAdd : d + R.1 = 2 * R.2 := Nat.sub_add_cancel hRaw.le
  change R.1 / d ≤ H at hThreshold
  have hMul : R.1 < (H + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_of_le hThreshold)
  have hCross : R.1 * (H + 2) < (2 * (H + 1)) * R.2 := by
    calc
      R.1 * (H + 2) = (H + 1) * R.1 + R.1 := by ring
      _ < (H + 1) * R.1 + (H + 1) * d := Nat.add_lt_add_left hMul _
      _ = (H + 1) * (d + R.1) := by ring
      _ = (2 * (H + 1)) * R.2 := by rw [hAdd]; ring
  have hDenQ : (0 : ℚ) < R.2 := by exact_mod_cast hDen
  apply (div_lt_div_iff₀ hDenQ (by positivity)).2
  exact_mod_cast hCross

private theorem weight_prod_le_pow {F : Finset ℕ} {L k : ℕ}
    (hL : 0 < L) (hFloor : ∀ p ∈ F, L ≤ p) (hCard : F.card ≤ k) :
    (∏ p ∈ F, W p) ≤ W L ^ k := by
  calc
    (∏ p ∈ F, W p) ≤ ∏ p ∈ F, W L :=
      Finset.prod_le_prod (fun p _ => zero_le_one.trans (weight_one p))
        (fun p hp => weight_antitone_of_pos hL (hFloor p hp))
    _ = W L ^ F.card := Finset.prod_const _
    _ ≤ W L ^ k := pow_le_pow_right₀ (weight_one L) hCard

/-- With six large exteriors, the eighth small exterior is below
`1191 * 10^27` and the first eight contribute at most 577 binary successor weight. -/
theorem core45_near_six_large_eight_small_weight_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → ∃ A ⊆ S, A.card = 7 ∧ c ∈ A ∧
      (∀ p ∈ A, p < (2 : ℕ) ^ 96) ∧ (∑ p ∈ A, padicValNat 2 (p + 1)) ≤ 478 ∧
      (∀ p ∈ A, (p = c ∨ p ∈ beforeSixthTable b c) ∨
        (58922351164924629223 ≤ p ∧ NearSixthCataloguedSuccessor b c p)) ∧
      ∃ v ∈ S \ A, v < 1191 * 10 ^ 27 ∧ (∀ p ∈ T \ A, v ≤ p) ∧
        (∑ p ∈ insert v A, padicValNat 2 (p + 1)) ≤ 577 := by
  intro P T S G hCount hG
  let C := coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 1191 * 10 ^ 27
  obtain ⟨A, hAS, hACard, hAHi, hWeight, hCatalog, hcA, R, hDen, hW, hThreshold⟩ :=
    core45_near_six_large_seven_small_weight_with_catalog_and_ratio h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  let Q := T \ A
  let D := C ∪ A
  have hAT : A ⊆ T := hAS.trans (Finset.filter_subset _ _)
  have hAP : A ⊆ P := hAT.trans Finset.sdiff_subset
  have hDP : D ⊆ P := Finset.union_subset hCP hAP
  have hQEq : P \ D = Q := by
    ext p
    simp [Q, T, D, C, Finset.mem_sdiff, not_or, and_assoc]
  have hGQ : G ⊆ Q := by
    intro p hp
    obtain ⟨hpT, hpBig⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpT, fun hpA => hpBig.not_ge (Finset.mem_filter.mp (hAS hpA)).2⟩
  have hQCount : Q.card + 7 = T.card := by
    have hDiff := Finset.card_sdiff_add_card_eq_card hAT
    change Q.card + A.card = T.card at hDiff
    omega
  have hRestCount : (Q \ G).card ≤ 7 := by
    have hDiff := Finset.card_sdiff_add_card_eq_card hGQ
    omega
  have hNE : Q.Nonempty := (Finset.card_pos.mp (by omega : 0 < G.card)).mono hGQ
  let v := Q.min' hNE
  have hvQ : v ∈ Q := Q.min'_mem hNE
  have hvMin (p : ℕ) (hp : p ∈ Q) : v ≤ p := Q.min'_le p hp
  have hL : 0 < L := by decide
  have hRaw := raw_products_lt_two_of_balance hP hBalance hDP hDen hW
  have hRatio := ratio_lt_limit_of_lowerThreshold hDen hRaw hThreshold
  have hm := (near_count_of_balance hP hBalance hm4 he4 hb hCP hc (hAP hcA)).2
  have he := (seed_exponents_ge hP hBalance hm4 he4 hb hCP).2
  have hvHi : v < L := by
    by_contra! hNot
    have hRest : (∏ p ∈ Q \ G, W p) ≤ W L ^ 7 :=
      weight_prod_le_pow hL (fun p hp => hNot.trans (hvMin p (Finset.mem_sdiff.mp hp).1)) hRestCount
    have hBig : (∏ p ∈ G, W p) ≤ W (10 ^ 45) ^ 6 :=
      weight_prod_le_pow (by decide) (fun p hp => (Finset.mem_filter.mp hp).2.le) hG.le
    have hTail : (∏ p ∈ Q, W p) ≤ W L ^ 7 * W (10 ^ 45) ^ 6 := by
      rw [← Finset.prod_sdiff hGQ]
      exact mul_le_mul hRest hBig (Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p))
        (pow_nonneg (zero_le_one.trans (weight_one L)) _)
    have hPrefixNonneg : 0 ≤ ∏ p ∈ D, W p :=
      Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
    have hTailNonneg : 0 ≤ ∏ p ∈ Q, W p :=
      Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
    have hUpperNonneg : 0 ≤ W L ^ 7 * W (10 ^ 45) ^ 6 :=
      mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one L)) _)
        (pow_nonneg (zero_le_one.trans (weight_one (10 ^ 45))) _)
    have hSplit : seedRatio m e * (∏ p ∈ D, W p) * (∏ p ∈ Q, W p) = 2 := by
      rw [← hQEq, mul_assoc, mul_comm (∏ p ∈ D, W p), Finset.prod_sdiff hDP]
      exact abundance_eq_of_balance hP hBalance
    have hImpossible : (2 : ℚ) < 2 := calc
      (2 : ℚ) = seedRatio m e * (∏ p ∈ D, W p) * (∏ p ∈ Q, W p) := hSplit.symm
      _ ≤ seedRatio 414 78 * (∏ p ∈ D, W p) * (W L ^ 7 * W (10 ^ 45) ^ 6) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hPrefixNonneg)
          hTail hTailNonneg (mul_nonneg (seedRatio_nonneg _ _) hPrefixNonneg)
      _ ≤ seedRatio 414 78 * (2 * ((17 * 10 ^ 28 : ℚ) + 1) / ((17 * 10 ^ 28 : ℚ) + 2)) *
          (W L ^ 7 * W (10 ^ 45) ^ 6) := by
        rw [show (∏ p ∈ D, W p) = (R.1 : ℚ) / R.2 from hW]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hRatio.le) (seedRatio_nonneg _ _)) hUpperNonneg
      _ < 2 := by dsimp [L]; decide +kernel
    exact (lt_irrefl (2 : ℚ)) hImpossible
  obtain ⟨hvT, hvA⟩ := Finset.mem_sdiff.mp hvQ
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hvT, hvHi.le.trans (by decide +kernel)⟩
  have hvWeight : padicValNat 2 (v + 1) ≤ 99 := binary_weight_le_of_bound hvHi (by decide +kernel)
  refine ⟨A, hAS, hACard, hcA, hAHi, hWeight, hCatalog, v, Finset.mem_sdiff.mpr ⟨hvS, hvA⟩,
    hvHi, hvMin, ?_⟩
  rw [Finset.sum_insert hvA]
  omega

#print axioms core45_near_six_large_eight_small_weight_at_twenty

end OMA.Erdos1052Z11NearSixLargeEightSmallWeight
