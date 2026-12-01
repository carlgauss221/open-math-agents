import Erdos1052Z11NearOnlyOneSmallSeedAt2446
import Erdos1052Z11SingleNonseed2446BaseAtTwenty
import Erdos1052Z11SingleNonseedWeightCut2446AtTwenty
import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11SophieBlocksAt2657And2659
import Erdos1052Z11SophieBlockPairs
import Erdos1052Z11ElevenSeedDivisorResiduesAt2446
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedProductsAt2446

open scoped BigOperators
open OMA.Erdos1052Z11NearOnlyOneSmallSeedAt2446 (core45_only_one_small_seed_at_2446)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11SingleNonseed2446BaseAtTwenty (core45_single_large_nonseed_2446_base_at_twenty)
open OMA.Erdos1052Z11SingleNonseedWeightCut2446AtTwenty (core45_single_nonseed_2446_weight_le_4195_at_twenty)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11SophieBlocksAt2657And2659 (sophie_normalized_blocks_at_2657_and_2659)
open OMA.Erdos1052Z11SophieBlockPairs (sophie_block_pairs_of_one_small)
open OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446 (core45_eleven_seed_divisor_mod_14676_at_2446)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option maxRecDepth 16000
set_option maxHeartbeats 10500000

/-- At exponent 2446 with six large exteriors and one large nonseed,
all three normalized blocks are products of pairs of prime exteriors. -/
theorem core45_seed_products_at_2446 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let _S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let A := plusBlock (m / 2)
    let D := minusBlock (m / 2)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (∃ x ∈ T, ∃ u ∈ T, ∃ v ∈ T, ∃ z ∈ T,
        x ≤ 10 ^ 45 ∧ x ∣ X ∧ 10 ^ 754 < u ∧ 10 ^ 45 < v ∧ v < z ∧ 10 ^ 399 < z ∧
        ({x, u, v, z} : Finset ℕ).card = 4 ∧ T.filter (fun p => p ∣ X) = {x, u, v, z} ∧
        ((A = x * u ∧ D = v * z) ∨ (D = x * u ∧ A = v * z))) ∧
      ∃ r y d, N = {r} ∧ y ∈ G ∧ d ∈ G ∧ y ≠ d ∧ y.Prime ∧ d.Prime ∧ Y = y * d ∧
        y % 14676 = 1 ∧ d % 14676 = 1 ∧ r < y ∧ r ∣ y + 1 ∧
        (∀ p ∈ G, p ∣ y + 1 → p = r) := by
  intro P T G S m e N X Y A D hCount hG hOne
  obtain ⟨_, _, _, hSmall, hNoSmallY, _, _⟩ :=
    core45_only_one_small_seed_at_2446 h hS hm4 he4 hb hCore he hCount hG hOne
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hBCard : B.card = 3 := by omega
  have hECard : E.card = 2 := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  constructor
  · obtain ⟨_, _, _, _, _, _, _, hmCases⟩ :=
      core45_single_large_nonseed_2446_base_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
    have hHalf : m / 2 = 2657 ∨ m / 2 = 2659 := by
      rcases hmCases with ⟨hm, _⟩ | ⟨hm, _⟩
      · change m = 5314 at hm
        rw [hm]
        exact Or.inl rfl
      · change m = 5318 at hm
        rw [hm]
        exact Or.inr rfl
    obtain ⟨hProd, hA, hD, hANonprime, hDNonprime⟩ := sophie_normalized_blocks_at_2657_and_2659 hHalf
    change A * D = (2 ^ (2 * (m / 2)) + 1) / 5 at hProd
    change m % 4 = 2 at hm4
    rw [show 2 * (m / 2) = m by omega] at hProd
    have hSFilter : (T.filter (fun p => p ∣ X)).filter (fun p => p ≤ 10 ^ 45) =
        S.filter (fun p => p ∣ X) := by
      ext p
      simp only [S, Finset.mem_filter]
      tauto
    have hGFilter : (T.filter (fun p => p ∣ X)).filter (fun p => ¬ p ≤ 10 ^ 45) = B := by
      ext p
      simp only [B, G, Finset.mem_filter, not_le]
      tauto
    have hSplit := Finset.card_filter_add_card_filter_not
      (s := T.filter (fun p => p ∣ X)) (fun p => p ≤ (10 : ℕ) ^ 45)
    rw [hSFilter, hGFilter, hSmall, hBCard] at hSplit
    have hDvd : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hXY
    exact sophie_block_pairs_of_one_small hPrime hDvd hProd hANonprime hDNonprime hA hD hSplit.symm hSmall
  · obtain ⟨r, hrN, _, y, hyG, hry, hrDvd, hyY, hOnly⟩ :=
      core45_single_nonseed_2446_weight_le_4195_at_twenty h hS hm4 he4 hb hCore he hCount hOne
    change y ∣ Y at hyY
    have hyE : y ∈ E := Finset.mem_filter.mpr ⟨hyG, hyY⟩
    have hEraseCard : (E.erase y).card = 1 := by rw [Finset.card_erase_of_mem hyE, hECard]
    obtain ⟨d, hErase⟩ := Finset.card_eq_one.mp hEraseCard
    have hdErase : d ∈ E.erase y := hErase.symm ▸ Finset.mem_singleton_self d
    have hdy : d ≠ y := Finset.ne_of_mem_erase hdErase
    obtain ⟨hdG, hdY⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hdErase)
    have hYDvd : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hXY
    have hSupport : T.filter (fun p => p ∣ Y) = E := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
        have hpBig : 10 ^ 45 < p := by
          by_contra! hSmall
          exact hNoSmallY p (Finset.mem_filter.mpr ⟨hpT, hSmall⟩) hpY
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpBig⟩, hpY⟩
      · intro hp
        obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpG).1, hpY⟩
    have hYProduct := prime_divisor_filter_product_eq hPrime hYDvd
    rw [hSupport] at hYProduct
    have hYEq : Y = y * d := calc
      Y = ∏ p ∈ E, p := hYProduct.symm
      _ = y * (∏ p ∈ E.erase y, p) := (Finset.mul_prod_erase E (fun p => p) hyE).symm
      _ = y * d := by rw [hErase, Finset.prod_singleton]
    have hMod (p : ℕ) (hp : p ∣ Y) : p % 14676 = 1 :=
      core45_eleven_seed_divisor_mod_14676_at_2446 h hS hm4 he4 hb hCore he
        (by simpa only [Y, e, he] using hp)
    exact ⟨r, y, d, hrN, hyG, hdG, hdy.symm,
      hPrime y (Finset.mem_filter.mp hyG).1, hPrime d (Finset.mem_filter.mp hdG).1,
      hYEq, hMod y hyY, hMod d hdY, hry, hrDvd, hOnly⟩

#print axioms core45_seed_products_at_2446

end OMA.Erdos1052Z11SeedProductsAt2446
