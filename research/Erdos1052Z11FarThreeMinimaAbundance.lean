import Erdos1052Z11WeightedExteriorAfterCore45
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarThreeMinimaAbundance

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le seedRatio_nonneg abundance_eq_of_balance)
open private W weight_one from Erdos1052Z11Without240283
open private weight_at_floor tail_weights_le_pow from Erdos1052Z11LargeTailAbundanceGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

private theorem three_minima_abundance_cap : ∀ b ∈ partners,
    (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W 117845041088275939327 * W 222800780807521697791 *
      W 383634630657928331263 ^ 12 * W (10 ^ 45) ^ 8 < 2 := by
  decide +kernel

/-- The three small-exterior floors force the abundance below two when there
are six large exteriors and at most twenty exteriors in total. -/
theorem core45_far_three_minima_abundance_false {n b p q r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    T.card ≤ 20 → G.card = 6 → p ∈ S → q ∈ S → p < q →
      117845041088275939327 ≤ p → 222800780807521697791 ≤ q →
      383634630657928331263 ≤ r →
      (∀ x ∈ S, x ≠ p → x ≠ q → r ≤ x) → False := by
  intro P T S G hCount hG hpS hqS hpq hp0 hq0 hr0 hRest
  let C := coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let R := (S.erase p).erase q
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCP
  have hSeed : seedRatio m e ≤ W (10 ^ 45) ^ 2 :=
    (seedRatio_le hm he).trans (by decide +kernel : seedRatio 382 78 ≤ W (10 ^ 45) ^ 2)
  have hWeightNonneg (x : ℕ) : 0 ≤ W x := zero_le_one.trans (weight_one x)
  have hProductNonneg (Q : Finset ℕ) : 0 ≤ ∏ x ∈ Q, W x :=
    Finset.prod_nonneg fun x _ => hWeightNonneg x

  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun x => x ≤ (10 : ℕ) ^ 45)
  have hqErase : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hpq.ne', hqS⟩
  have hRCount : R.card ≤ 12 := by
    change ((S.erase p).erase q).card ≤ 12
    rw [Finset.card_erase_of_mem hqErase, Finset.card_erase_of_mem hpS]
    omega
  have hRProd : (∏ x ∈ R, W x) ≤ W 383634630657928331263 ^ 12 := by
    apply tail_weights_le_pow (by decide) hRCount
    intro x hx
    obtain ⟨hxq, hxErase⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxp, hxS⟩ := Finset.mem_erase.mp hxErase
    exact hr0.trans (hRest x hxS hxp hxq)
  have hpWeight : W p ≤ W 117845041088275939327 := weight_at_floor (by decide) hp0
  have hqWeight : W q ≤ W 222800780807521697791 := weight_at_floor (by decide) hq0
  have hSmall : (∏ x ∈ S, W x) ≤
      W 117845041088275939327 * W 222800780807521697791 * W 383634630657928331263 ^ 12 := calc
    _ = ((∏ x ∈ R, W x) * W q) * W p := by
      change (∏ x ∈ S, W x) = ((∏ x ∈ (S.erase p).erase q, W x) * W q) * W p
      rw [Finset.prod_erase_mul (S.erase p) W hqErase, Finset.prod_erase_mul S W hpS]
    _ ≤ (W 383634630657928331263 ^ 12 * W 222800780807521697791) * W 117845041088275939327 :=
      mul_le_mul (mul_le_mul hRProd hqWeight (hWeightNonneg q) (pow_nonneg (hWeightNonneg _) _))
        hpWeight (hWeightNonneg p) (mul_nonneg (pow_nonneg (hWeightNonneg _) _) (hWeightNonneg _))
    _ = _ := by ac_rfl

  have hLarge : (∏ x ∈ G, W x) ≤ W (10 ^ 45) ^ 6 :=
    tail_weights_le_pow (by decide) hG.le fun x hx => (Finset.mem_filter.mp hx).2.le
  have hLargeAndSeeds : seedRatio m e * (∏ x ∈ G, W x) ≤ W (10 ^ 45) ^ 8 := calc
    _ ≤ W (10 ^ 45) ^ 2 * W (10 ^ 45) ^ 6 :=
      mul_le_mul hSeed hLarge (hProductNonneg G) (pow_nonneg (hWeightNonneg _) _)
    _ = _ := (pow_add _ 2 6).symm
  have hProductPartition : (∏ x ∈ S, W x) * (∏ x ∈ G, W x) = ∏ x ∈ T, W x := by
    simpa only [S, G, not_le] using
      Finset.prod_filter_mul_prod_filter_not T (fun x => x ≤ (10 : ℕ) ^ 45) W
  have hBalance := abundance_eq_of_balance hP E
  rw [← Finset.prod_sdiff (f := W) hCP] at hBalance
  change seedRatio m e * ((∏ x ∈ T, W x) * (∏ x ∈ C, W x)) = 2 at hBalance
  rw [← hProductPartition] at hBalance
  apply (lt_irrefl (2 : ℚ))
  calc
    (2 : ℚ) = seedRatio m e * (((∏ x ∈ S, W x) * (∏ x ∈ G, W x)) * (∏ x ∈ C, W x)) :=
      hBalance.symm
    _ = ((∏ x ∈ C, W x) * (∏ x ∈ S, W x)) * (seedRatio m e * (∏ x ∈ G, W x)) := by ac_rfl
    _ ≤ ((∏ x ∈ C, W x) *
        (W 117845041088275939327 * W 222800780807521697791 * W 383634630657928331263 ^ 12)) *
        W (10 ^ 45) ^ 8 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSmall (hProductNonneg C)) hLargeAndSeeds
        (mul_nonneg (seedRatio_nonneg m e) (hProductNonneg G))
        (mul_nonneg (hProductNonneg C)
          (mul_nonneg (mul_nonneg (hWeightNonneg _) (hWeightNonneg _)) (pow_nonneg (hWeightNonneg _) _)))
    _ < 2 := by simpa only [mul_assoc] using three_minima_abundance_cap b hb

#print axioms core45_far_three_minima_abundance_false

end OMA.Erdos1052Z11FarThreeMinimaAbundance
