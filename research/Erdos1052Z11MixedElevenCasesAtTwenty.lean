import Erdos1052Z11MixedFourDenominatorAtTwenty
import Erdos1052Z11MixedElevenBoundConstants
import Erdos1052Z11KnownSeedDenominators
import Erdos1052Z11TwoBinaryTwoNonseedTwoCasesAtTwenty

namespace OMA.Erdos1052Z11MixedElevenCasesAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11MixedFourDenominatorAtTwenty
  (core45_four_denominator_model_with_binary_link_at_twenty)
open OMA.Erdos1052Z11MixedElevenBoundConstants (mixedScale mixed_eleven_case_bounds)
open OMA.Erdos1052Z11KnownSeedDenominators (two_support_product_bound)
open OMA.Erdos1052Z11TwoBinaryTwoNonseedTwoCasesAtTwenty
  (core45_two_binary_two_nonseed_two_cases_at_twenty)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 12000

/-- Both seed exponents are bounded in the profile with two large binary
factors and two large primes outside both seeds. -/
theorem core45_mixed_eleven_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 2 →
    (m = 5314 ∧ e ≤ 13070) ∨ (m = 5318 ∧ e ≤ 13078) := by
  intro P T G m e B N hCount hG hB hN
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  have hm := core45_two_binary_two_nonseed_two_cases_at_twenty
    h hS hm4 he4 hb hCore hCount hG hB hN
  obtain ⟨q, _, hD, hPos, hR, hDen, hBalance, hED, hE, hSeed, hJ⟩ :=
    core45_four_denominator_model_with_binary_link_at_twenty h hS hm4 he4 hb hCore
      hCount hG hB hN
  let D := insert (11 ^ e) (G \ insert q B)
  let R := (∏ p ∈ C ∪ S, W p) * ((W (2 ^ m) * ∏ p ∈ B, W p) * W q)
  change D.card = 4 at hD
  change ∀ p ∈ D, 0 < p at hPos
  change 0 ≤ R at hR
  change R.den ≤ 10 ^ 697 * 2 ^ (m - 382) at hDen
  change R * (∏ p ∈ D, W p) = 2 at hBalance
  change E ⊆ D.erase (11 ^ e) at hED
  have hScale : 1022 * R.den < mixedScale m :=
    (Nat.mul_le_mul_left 1022 hDen).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide)
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  have hx : 11 ^ e ∈ D := Finset.mem_insert_self _ _
  exact mixed_eleven_case_bounds hm he4 hSeed hJ
    (two_support_product_bound hD hx hED hE hPos hR hScale hBalance)

#print axioms core45_mixed_eleven_cases_at_twenty

end OMA.Erdos1052Z11MixedElevenCasesAtTwenty
