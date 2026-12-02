import Erdos1052Z11SevenLargeBinaryBoundAtTwenty
import Erdos1052Z11SixLargeAtTwentyExponents
import Erdos1052Z11NearSmallProductOfSevenLarge

namespace OMA.Erdos1052Z11EightLargeProfilesAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_small_product_of_card)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge (core45_near_small_product_at_twenty_of_large_count)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

/-- Eight large exteriors leave twelve small ones, with a bounded product in
each close-prime profile. The large exteriors partition by seed support. -/
theorem core45_eight_large_profiles_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 8 → T.card = 20 ∧ S.card = 12 ∧
      B.card + E.card + N.card = 8 ∧ 2 ≤ B.card ∧ 1 ≤ E.card ∧ E.card ≤ 5 ∧
      1 ≤ N.card ∧ N.card ≤ 5 ∧ (∏ p ∈ S, p) ≤ 10 ^ 361 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → (∏ p ∈ S, p) ≤ 10 ^ 355) := by
  intro P T S G m e B E N hCount hG
  obtain ⟨hT, hPart, hTotal, hB, hE, hN⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount
      (show 6 ≤ G.card by omega)
  change T.card = 20 at hT
  change S.card + G.card = T.card at hPart
  change B.card + E.card + N.card = G.card at hTotal
  change 2 ≤ B.card at hB
  change 1 ≤ E.card at hE
  change 1 ≤ N.card at hN
  have hSSize : S.card = 12 := by omega
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : (∏ p ∈ S, p) ≤ 10 ^ 355 :=
    core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 12 hSSize.le
  refine ⟨hT, hSSize, hTotal.trans hG, hB, hE, by omega, hN, by omega, ?_, hFar⟩
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    have hNear := core45_near_small_product_at_twenty_of_large_count
      h hS hm4 he4 hb hCore hc hcD hCount (show 7 ≤ G.card by omega) hG.le
    change (∏ p ∈ S, p) ≤ 10 ^ (45 * (20 - G.card - 10) + 271) at hNear
    simpa only [hG] using hNear
  · exact (hFar fun c hc hcD => hClose ⟨c, hc, hcD⟩).trans (by decide +kernel)

#print axioms core45_eight_large_profiles_at_twenty

end OMA.Erdos1052Z11EightLargeProfilesAtTwenty
