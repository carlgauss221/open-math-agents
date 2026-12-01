import Erdos1052Z11TwoLargeNonseedTwoElevenBound

namespace OMA.Erdos1052Z11TwoLargeNonseedElevenCap

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeSeedCountCases (core45_six_large_seed_count_cases)
open OMA.Erdos1052Z11TwoLargeNonseedElevenBound
  (core45_eleven_le_10179_of_two_large_nonseeds_one_large_eleven)
open OMA.Erdos1052Z11TwoLargeNonseedTwoElevenBound
  (core45_eleven_le_20360_of_two_large_nonseeds_two_large_eleven)

/-- With at most eighteen exterior primes and at most six above the cutoff,
two large exterior primes outside both seeds imply an upper bound on v₁₁(n). -/
theorem core45_eleven_le_20360_of_two_large_nonseeds {n b : ℕ}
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
    T.card ≤ 18 → G.card ≤ 6 → N.card = 2 → e ≤ 20360 := by
  intro P T G m e N hCount hG hN
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  by_cases hE : E.card = 2
  · exact core45_eleven_le_20360_of_two_large_nonseeds_two_large_eleven
      h hS hm4 he4 hb hCore hCount hG hN hE
  · have hE1 : E.card = 1 := by omega
    have hCap := core45_eleven_le_10179_of_two_large_nonseeds_one_large_eleven
      h hS hm4 he4 hb hCore hCount hG hN hE1
    exact hCap.trans (by decide)

/-- Above the bounded range, the six large exterior primes split into two
binary-seed divisors, one eleven-seed divisor, and three outside both seeds. -/
theorem core45_large_seed_counts_of_eleven_gt_20360 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : 20360 < n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → B.card = 2 ∧ E.card = 1 ∧ N.card = 3 := by
  intro P T G m e B E N hCount hG
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hN : N.card ≠ 2 := fun hN =>
    he.not_ge (core45_eleven_le_20360_of_two_large_nonseeds h hS hm4 he4 hb hCore hCount hG hN)
  omega

#print axioms core45_eleven_le_20360_of_two_large_nonseeds
#print axioms core45_large_seed_counts_of_eleven_gt_20360

end OMA.Erdos1052Z11TwoLargeNonseedElevenCap
