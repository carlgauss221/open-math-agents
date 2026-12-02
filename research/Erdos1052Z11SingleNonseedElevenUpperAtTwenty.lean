import Erdos1052Z11ElevenUpperConstantsAtTwenty
import Erdos1052Z11FourDenominatorModelAtTwenty
import Erdos1052Z11TwoBinaryCasesUniformAtTwenty

/-! An upper bound for the eleven exponent with one large nonseed. -/

namespace OMA.Erdos1052Z11SingleNonseedElevenUpperAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FourDenominatorModelAtTwenty (core45_four_denominator_model_at_twenty)
open OMA.Erdos1052Z11KnownSeedDenominators (two_support_product_bound)
open OMA.Erdos1052Z11ElevenUpperConstantsAtTwenty
open OMA.Erdos1052Z11TwoBinaryCasesUniformAtTwenty
  (core45_single_large_nonseed_two_binary_cases_at_twenty)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 22000

/-- With a single large nonseed, both cores have eleven exponent at most 13738. -/
theorem core45_single_large_nonseed_eleven_le_13738_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≤ 13738 := by
  intro P T G m e N hCount hG hOne
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let J := S.filter (fun p => p ∣ Y)
  let R := (∏ p ∈ coreWith2179742219647188991 b ∪ S, W p) * (W (2 ^ m) * ∏ p ∈ B, W p)
  let D := insert (11 ^ e) (G \ B)
  let L := elevenScale
  have hmCases := (core45_single_large_nonseed_two_binary_cases_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne).1
  change m = 5314 ∨ m = 5318 at hmCases
  have hmBound : m ≤ 5318 := hmCases.elim
    (fun h => h.symm ▸ (by decide : 5314 ≤ 5318))
    (fun h => h.symm ▸ Nat.le_refl 5318)
  have hModel := core45_four_denominator_model_at_twenty h hS hm4 he4 hb hCore hmBound
    hCount hG hOne
  change D.card = 4 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧
    R.den ≤ 10 ^ 697 * 2 ^ 5318 ∧ R * (∏ p ∈ D, W p) = 2 ∧
    E ⊆ D.erase (11 ^ e) ∧ E.card = 2 ∧
    1 + 11 ^ e = 122 * ((∏ p ∈ E, p) * ∏ p ∈ J, p) ∧ (∏ p ∈ J, p) ≤ 10 ^ 503 at hModel
  obtain ⟨hD, hPos, hR, hDen, hBalance, hE, hECard, hSeed, hJProd⟩ := hModel
  have hScale : 1022 * R.den < L :=
    (Nat.mul_le_mul_left 1022 hDen).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide) reducedDenominatorCap_pos)
  have hEither := two_support_product_bound (D := D) (E := E) (x := 11 ^ e) (R := R) (L := L)
    hD (Finset.mem_insert_self _ _) hE hECard hPos hR hScale hBalance
  have hPow : (11 : ℕ) ^ e < 11 ^ 13742 := by
    rcases hEither with hSmall | hProd
    · exact hSmall.trans_le eleven_scale_four_le
    · calc
        _ < 1 + 11 ^ e := Nat.lt_add_of_pos_left (by decide)
        _ = 122 * ((∏ p ∈ E, p) * ∏ p ∈ J, p) := hSeed
        _ ≤ 122 * (L ^ 6 * 10 ^ 503) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hProd.le hJProd)
        _ ≤ _ := eleven_scale_seed_le
  exact eleven_le_13738_of_power hPow he4

#print axioms core45_single_large_nonseed_eleven_le_13738_at_twenty

end OMA.Erdos1052Z11SingleNonseedElevenUpperAtTwenty
