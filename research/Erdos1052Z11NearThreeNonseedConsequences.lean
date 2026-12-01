import Erdos1052Z11NearThreeLargeBinaryFactors

namespace OMA.Erdos1052Z11NearThreeNonseedConsequences

open scoped BigOperators
set_option maxRecDepth 24000
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearThreeLargeBinaryFactors (core45_near_three_large_binary_factors_at_eighteen)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearEighteenNonseedWeight (core45_near_nonseed_budget_at_seven_large)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (core45_near_seven_large_at_eighteen)
open OMA.Erdos1052Z11NearEighteenExponentWindow (core45_near_eighteen_exponent_window)
open OMA.Erdos1052Z11NearEighteenLargeSeedProducts (eleven_half_prime_of_normalized_seed_prime)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog (nearSevenLargeElevenPrimeIndices)

/-- With at most three large exterior primes outside the two seeds, one
successor contributes at least 1300 to the binary valuation. -/
theorem core45_near_nonseed_weight_ge_1300_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → ∃ r ∈ N, 1300 ≤ padicValNat 2 (r + 1) := by
  intro P T G m e N hCount
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hCard : N.card ≤ 3 := (core45_near_three_large_binary_factors_at_eighteen
    h hS hm4 he4 hb hCore hc hcD hCount).2.1
  have hG : G.card = 7 := core45_near_seven_large_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hBudget : m + N.card ≤ 1111 + ∑ p ∈ N, w p :=
    (core45_near_nonseed_budget_at_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG).2.2
  have hmLo : 5006 ≤ m := (core45_near_eighteen_exponent_window h hS hm4 he4 hb hCore hc hcD hCount).1
  by_contra hNo
  have hEach (p : ℕ) (hp : p ∈ N) : w p ≤ 1299 := by
    by_contra! hGt
    exact hNo ⟨p,hp,Nat.succ_le_of_lt hGt⟩
  have hSum : (∑ p ∈ N, w p) ≤ N.card * 1299 := by
    calc
      _ ≤ ∑ _ ∈ N, (1299 : ℕ) := Finset.sum_le_sum hEach
      _ = _ := by simp
  omega

/-- Exactly three large exteriors outside the seeds leave one eleven factor.
It equals the entire normalized eleven seed. -/
theorem core45_near_eleven_prime_of_three_nonseeds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card = 3 → Y ∈ G ∧ Y.Prime ∧ (e / 2).Prime ∧
      e / 2 ∈ nearSevenLargeElevenPrimeIndices := by
  intro P T G m e Y N hCount hThree
  let E := G.filter (fun p => p ∣ Y)
  have hECard : E.card = 1 := ((core45_near_three_large_binary_factors_at_eighteen
    h hS hm4 he4 hb hCore hc hcD hCount).2.2 hThree).2
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hECard
  have hyE : y ∈ E := hy.symm ▸ Finset.mem_singleton_self y
  have hyG : y ∈ G := (Finset.mem_filter.mp hyE).1
  have hyP : y ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyG).1).1
  have hyPrime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hyP))
  obtain ⟨_,_,_,_,hProduct,_,_,_,_,_,_,_,_⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change (∏ p ∈ E,p) = Y at hProduct
  rw [hy, Finset.prod_singleton] at hProduct
  have hYPrime : Y.Prime := hProduct ▸ hyPrime
  obtain ⟨_,_,_,_,heLo,_,hCases⟩ :=
    core45_near_eighteen_exponent_window h hS hm4 he4 hb hCore hc hcD hCount
  change 382 ≤ e at heLo
  have htPrime : (e / 2).Prime := eleven_half_prime_of_normalized_seed_prime he4 (by omega) hYPrime
  refine ⟨hProduct ▸ hyG,hYPrime,htPrime,?_⟩
  change ((e / 2).Prime ∧ e / 2 ∈ nearSevenLargeElevenPrimeIndices) ∨
    e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 at hCases
  rcases hCases with hYes | hSquare | hMixed | hLast
  · exact hYes.2
  · have hD := (Nat.dvd_prime (hSquare ▸ htPrime)).mp (by decide : 191 ∣ 191 ^ 2)
    exact ((by decide : ¬ (191 = 1 ∨ 191 = 191 ^ 2)) hD).elim
  · have hD := (Nat.dvd_prime (hMixed ▸ htPrime)).mp (by decide : 191 ∣ 191 * 193)
    exact ((by decide : ¬ (191 = 1 ∨ 191 = 191 * 193)) hD).elim
  · have hD := (Nat.dvd_prime (hLast ▸ htPrime)).mp (by decide : 193 ∣ 193 ^ 2)
    exact ((by decide : ¬ (193 = 1 ∨ 193 = 193 ^ 2)) hD).elim

#print axioms core45_near_nonseed_weight_ge_1300_at_eighteen
#print axioms core45_near_eleven_prime_of_three_nonseeds

end OMA.Erdos1052Z11NearThreeNonseedConsequences
