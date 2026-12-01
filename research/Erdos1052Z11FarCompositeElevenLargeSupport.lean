import Erdos1052Z11CoprimeElevenSeedBlocks
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FourLargeJointValuationBound
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarCompositeElevenLargeSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CoprimeElevenSeedBlocks (coprime_eleven_seed_blocks_with_quotients_large)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (eleven_square_seed_blocks)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11FourLargeJointValuationBound (large_exterior_filter_eq_sdiff)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1206

/-- Each normalized eleven-seed block larger than the small exterior product
requires a distinct large exterior prime. -/
theorem core45_far_composite_eleven_large_support {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 18 → (t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2) →
    2 ≤ (G.filter (fun p => p ∣ Y)).card ∧
      (t = 191 * 193 → 3 ≤ (G.filter (fun p => p ∣ Y)).card) := by
  intro P T G t Y hCount ht
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hSmall : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hGDef : G = T \ S := large_exterior_filter_eq_sdiff T
  have count_of_blocks {D : List ℕ} (hProd : D.prod = Y)
      (hLarge : ∀ d ∈ D, (10 : ℕ) ^ 284 < d) :
      D.length ≤ (G.filter (fun p => p ∣ Y)).card := by
    obtain ⟨V, hV, hVCard, hVDiv⟩ := separate_list_factors_outside_prefix
      (Finset.filter_subset _ _) hPrime (hProd.symm ▸ hYDiv)
      (fun d hd => hSmall.trans_lt (hLarge d hd))
    rw [← hVCard]
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨hGDef.symm ▸ hV hp, hProd ▸ hVDiv p hp⟩
  have hDouble : n.factorization 11 = 2 * t := by dsimp only [t]; omega
  have hYIndex (u : ℕ) (hu : t = u) : Y = (1 + 11 ^ (2 * u)) / 122 :=
    congrArg (fun e : ℕ => (1 + 11 ^ e) / 122) (hDouble.trans (congrArg (2 * ·) hu))
  have square_count {q : ℕ} (hq : q = 191 ∨ q = 193) (htq : t = q ^ 2) :
      2 ≤ (G.filter (fun p => p ∣ Y)).card := by
    obtain ⟨A, B, hFactor, _, _, hALarge, _, hBLarge, _⟩ := eleven_square_seed_blocks hq
    have hProd : ([A, B] : List ℕ).prod = Y := by
      simpa only [List.prod_cons, List.prod_nil, Nat.mul_one] using ((hYIndex _ htq).trans hFactor).symm
    refine count_of_blocks hProd ?_
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ((Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 284 ≤ 395)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))).trans_lt hALarge
    · exact (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 284 ≤ 1206)).trans_lt hBLarge
  have mixed_count (hMix : t = 191 * 193) :
      3 ≤ (G.filter (fun p => p ∣ Y)).card := by
    have hNo2 : ¬ 2 ∣ Y := by
      intro hDiv
      have hMem := mem_of_prime_dvd_prime_product hPrime Nat.prime_two (hDiv.trans hYDiv)
      have h2P : 2 ∈ P := (Finset.mem_sdiff.mp hMem).1
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp h2P).1).1 rfl
    have hNo61 : ¬ 61 ∣ Y := by
      intro hDiv
      have hMem := mem_of_prime_dvd_prime_product hPrime (by decide : Nat.Prime 61) (hDiv.trans hYDiv)
      have h61 : ∀ b ∈ partners, 61 ∈ coreWith2179742219647188991 b := by decide +kernel
      exact (Finset.mem_sdiff.mp hMem).2 (h61 b hb)
    have hYMix := hYIndex _ hMix
    obtain ⟨A, B, C, hFactor, hALarge, hBLarge, hCLarge, _, _⟩ :=
      coprime_eleven_seed_blocks_with_quotients_large (a := 191) (d := 193)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (hYMix ▸ hNo2) (hYMix ▸ hNo61)
    have hProd : ([A, B, C] : List ℕ).prod = Y := by
      simpa only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc] using
        (hYMix.trans hFactor).symm
    have hFloor : (10 : ℕ) ^ 284 ≤ 10 ^ 394 :=
      Nat.pow_le_pow_right (by decide) (by decide)
    refine count_of_blocks hProd ?_
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact hFloor.trans_lt hALarge
    · exact hFloor.trans_lt hBLarge
    · exact hFloor.trans_lt hCLarge
  refine ⟨?_, mixed_count⟩
  rcases ht with h191 | hMix | h193
  · exact square_count (Or.inl rfl) h191
  · exact (by decide : (2 : ℕ) ≤ 3).trans (mixed_count hMix)
  · exact square_count (Or.inr rfl) h193

#print axioms core45_far_composite_eleven_large_support

end OMA.Erdos1052Z11FarCompositeElevenLargeSupport
