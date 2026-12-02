import Erdos1052Z11CompositeElevenLargeSupportAtTwenty
import Erdos1052Z11EightLargeElevenPowerBound

namespace OMA.Erdos1052Z11CompositeElevenRankedSupportAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (squareHalfIndices)
open OMA.Erdos1052Z11CompositeElevenLargeSupportAtTwenty
open OMA.Erdos1052Z11EightLargeElevenPowerBound
open OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty (core45_at_most_nine_large_at_twenty)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 400000

private def rankScale : ℕ := 4095 * 10 ^ 555

private theorem one_remaining_factor_contradiction {n b r cut : ℕ} {F : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    G.card + 1 = r → F ⊆ E → (∏ p ∈ F, p) ≤ 10 ^ 5400 →
    (∏ p ∈ S, p) ≤ 10 ^ 361 → (E \ F).card = 1 →
    2 * (2 ^ (r + 1) - 1) * (10 ^ 194 * 10 ^ 361) < rankScale →
    122 * 10 ^ 361 * 10 ^ 5400 * rankScale ^ (2 ^ (r - 1)) < 11 ^ cut →
    cut ≤ n.factorization 11 → False := by
  intro P T S G E hRank hFE hFProd hSProd hRemain hScale hNumeric hCut
  have hPower := core45_eleven_power_bound_of_remaining_large_factors
    (F := F) (M := 10 ^ 361) (K := 10 ^ 5400) (L := rankScale) (r := r)
    h hS hm4 he4 hb hCore hRank hFE hFProd hSProd hScale
  change 11 ^ n.factorization 11 ≤ rankScale ^ (2 ^ (r - 1)) ∨
    11 ^ n.factorization 11 ≤
      122 * 10 ^ 361 * 10 ^ 5400 * rankScale ^ (2 ^ r - 2 ^ (r - (E \ F).card)) at hPower
  have hr : r - 1 + 1 = r := by omega
  have hSplit : (2 : ℕ) ^ r - 2 ^ (r - 1) = 2 ^ (r - 1) := by
    conv_lhs => lhs; rw [← hr, pow_succ]
    omega
  rw [hRemain, hSplit] at hPower
  have hCoeff : 0 < 122 * (10 : ℕ) ^ 361 * 10 ^ 5400 := by positivity
  have hUpper := hPower.elim
    (fun hFirst => hFirst.trans (Nat.le_mul_of_pos_left _ hCoeff)) id
  exact ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hCut).trans hUpper).not_gt hNumeric

/-- A composite eleven half-index requires at least four large eleven-seed factors
when there are eight large exteriors, and at least three when there are nine. -/
theorem core45_composite_eleven_ranked_support_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 20 → 8 ≤ G.card → ¬ t.Prime →
      3 ≤ E.card ∧ (G.card = 8 → 4 ≤ E.card) := by
  intro P T G t E hCount hLo hComp
  have hGHi : G.card ≤ 9 := core45_at_most_nine_large_at_twenty h hS hm4 he4 hb hCore hCount
  have hSProd := core45_small_exterior_product_le_at_twenty_of_eight_large
    h hS hm4 he4 hb hCore hCount hLo
  obtain ⟨F,hFE,hFCard,hFProd⟩ :=
    core45_composite_eleven_small_factor_subset_at_twenty h hS hm4 he4 hb hCore hCount hLo hComp
  change F ⊆ E at hFE
  change F.card = (if t ∈ squareHalfIndices then 1 else 2) at hFCard
  have hCard := Finset.card_sdiff_of_subset hFE
  by_cases hEight : G.card = 8
  · obtain ⟨hThree,ht,_⟩ :=
      core45_eight_large_composite_eleven_cases_at_twenty h hS hm4 he4 hb hCore hCount hEight hComp
    change 3 ≤ E.card at hThree
    change t ∈ ({80029,80867,81253,86657,96073,115937,124871} : Finset ℕ) at ht
    have hNonSquare : t ∉ squareHalfIndices := by
      simp only [squareHalfIndices,Finset.mem_insert,Finset.mem_singleton] at ht ⊢
      omega
    rw [if_neg hNonSquare] at hFCard
    refine ⟨hThree,fun _ => ?_⟩
    by_contra! hSmall
    have hRemain : (E \ F).card = 1 := by omega
    have htLo : 80029 ≤ t := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      omega
    have hCut : 160058 ≤ n.factorization 11 := by dsimp only [t] at htLo; omega
    exact one_remaining_factor_contradiction (F := F) (r := 9) (cut := 160058)
      h hS hm4 he4 hb hCore (show G.card + 1 = 9 by rw [hEight]) hFE hFProd hSProd hRemain
      (by decide +kernel) (by decide +kernel) hCut
  · have hNine : G.card = 9 := by omega
    refine ⟨?_,fun hEq => absurd hEq hEight⟩
    by_contra! hSmall
    have hTwo := (core45_composite_eleven_large_support_at_twenty
      h hS hm4 he4 hb hCore hCount hLo hComp).1
    change 2 ≤ E.card at hTwo
    have hExact : E.card = 2 := by omega
    have ht := core45_nine_large_two_eleven_composite_cases_at_twenty
      h hS hm4 he4 hb hCore hCount hNine hExact hComp
    change t = 175561 ∨ t = 177241 at ht
    have hSquare : t ∈ squareHalfIndices := by
      simp only [squareHalfIndices,Finset.mem_insert,Finset.mem_singleton]
      omega
    rw [if_pos hSquare] at hFCard
    have hRemain : (E \ F).card = 1 := by omega
    have htLo : 175561 ≤ t := by omega
    have hCut : 351122 ≤ n.factorization 11 := by dsimp only [t] at htLo; omega
    exact one_remaining_factor_contradiction (F := F) (r := 10) (cut := 351122)
      h hS hm4 he4 hb hCore (show G.card + 1 = 10 by rw [hNine]) hFE hFProd hSProd hRemain
      (by decide +kernel) (by decide +kernel) hCut

#print axioms core45_composite_eleven_ranked_support_at_twenty

end OMA.Erdos1052Z11CompositeElevenRankedSupportAtTwenty
