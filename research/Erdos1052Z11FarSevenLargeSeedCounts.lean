import Erdos1052Z11FarSevenLargeAndElevenSmall
import Erdos1052Z11SmallSeedPrimePacking
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSevenLargeSeedCounts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private two_le_support_card disjoint_support_of_coprime from Erdos1052Z11SmallSeedPrimePacking

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

/-- Three composite factors of a product of distinct primes use at least six primes. -/
theorem six_le_support_card_of_three_composites {T : Finset ℕ} {A B Y : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : A * B * Y ∣ ∏ p ∈ T, p)
    (hA : 1 < A) (hB : 1 < B) (hY : 1 < Y)
    (hNA : ¬ A.Prime) (hNB : ¬ B.Prime) (hNY : ¬ Y.Prime) :
    6 ≤ (T.filter fun p => p ∣ A * B * Y).card := by
  let support (x : ℕ) := T.filter fun p => p ∣ x
  let X := A * B * Y
  have hAB : A * B ∣ X := dvd_mul_right _ _
  have hAFactor : A ∣ A * B := dvd_mul_right _ _
  have hBFactor : B ∣ A * B := dvd_mul_left _ _
  have hYFactor : Y ∣ X := dvd_mul_left _ _
  have hADvd := hAFactor.trans hAB
  have hBDvd := hBFactor.trans hAB
  have hCardA : 2 ≤ (support A).card := two_le_support_card hPrime (hADvd.trans hDvd) hA hNA
  have hCardB : 2 ≤ (support B).card := two_le_support_card hPrime (hBDvd.trans hDvd) hB hNB
  have hCardY : 2 ≤ (support Y).card := two_le_support_card hPrime (hYFactor.trans hDvd) hY hNY
  have hCoprime := coprime_of_mul_dvd_prime_product hPrime hDvd
  have hDisjAB : Disjoint (support A) (support B) :=
    disjoint_support_of_coprime hPrime (coprime_of_mul_dvd_prime_product hPrime (hAB.trans hDvd))
  have hDisjAY : Disjoint (support A) (support Y) :=
    disjoint_support_of_coprime hPrime (hCoprime.coprime_dvd_left hAFactor)
  have hDisjBY : Disjoint (support B) (support Y) :=
    disjoint_support_of_coprime hPrime (hCoprime.coprime_dvd_left hBFactor)
  have hSub {x : ℕ} (hx : x ∣ X) : support x ⊆ support X :=
    Finset.monotone_filter_right T (fun _ _ h => h.trans hx)
  have hUnion : support A ∪ support B ∪ support Y ⊆ support X :=
    Finset.union_subset (Finset.union_subset (hSub hADvd) (hSub hBDvd)) (hSub hYFactor)
  have hUnionCard := Finset.card_le_card hUnion
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisjAY, hDisjBY⟩),
    Finset.card_union_of_disjoint hDisjAB] at hUnionCard
  change 6 ≤ (support X).card
  omega

/-- At most two small seed divisors leave at least four large seed divisors
when both normalized binary blocks and the normalized eleven seed are composite. -/
theorem core45_far_four_large_seed_primes_of_composite {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hBlocks : ∃ A B : ℕ, A * B = (2 ^ padicValNat 2 n + 1) / 5 ∧
      1 < A ∧ 1 < B ∧ ¬ A.Prime ∧ ¬ B.Prime)
    (hEleven : let Y := (1 + 11 ^ n.factorization 11) / 122
      1 < Y ∧ ¬ Y.Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e
    let N := G.filter fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e
    T.card ≤ 18 → K.card ≤ 2 → 4 ≤ (G.filter fun p => p ∣ X ∨ p ∣ Y).card ∧ N.card ≤ 3 := by
  intro P T S G m e X Y K N hCount hSmall
  have hG : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  obtain ⟨A, B, hAB, hA, hB, hNA, hNB⟩ := hBlocks
  change A * B = X at hAB
  obtain ⟨hY, hNY⟩ : 1 < Y ∧ ¬ Y.Prime := hEleven
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hSix : 6 ≤ (T.filter fun p => p ∣ X * Y).card := by
    rw [← hAB] at hXY ⊢
    exact six_le_support_card_of_three_composites hPrime hXY hA hB hY hNA hNB hNY
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have raw_of_product {p : ℕ} (hp : p ∈ T) (hpDvd : p ∣ X * Y) :
      p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e :=
    ((hPrime p hp).dvd_mul.mp hpDvd).imp
      (fun hpX => hpX.trans (Nat.div_dvd_of_dvd h5))
      (fun hpY => hpY.trans (Nat.div_dvd_of_dvd h122))
  have hSmallProd : (S.filter fun p => p ∣ X * Y).card ≤ K.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpS, hpDvd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, raw_of_product (Finset.mem_filter.mp hpS).1 hpDvd⟩
  have hNBound : N.card ≤ (G.filter fun p => ¬ p ∣ X * Y).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpG, hpX, hpY⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpG, fun hpDvd =>
      (raw_of_product (Finset.mem_filter.mp hpG).1 hpDvd).elim hpX hpY⟩
  have hLargeSmall : (G.filter fun p => p ∣ X * Y).card +
      (S.filter fun p => p ∣ X * Y).card = (T.filter fun p => p ∣ X * Y).card := by
    change ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ X * Y)).card +
      ((T.filter (fun p => p ≤ 10 ^ 45)).filter (fun p => p ∣ X * Y)).card = _
    rw [Finset.filter_comm (fun p => 10 ^ 45 < p) (fun p => p ∣ X * Y) T,
      Finset.filter_comm (fun p => p ≤ 10 ^ 45) (fun p => p ∣ X * Y) T]
    simpa only [not_lt] using Finset.card_filter_add_card_filter_not
      (s := T.filter fun p => p ∣ X * Y) (fun p => 10 ^ 45 < p)
  have hPartition := Finset.card_filter_add_card_filter_not (s := G) (fun p => p ∣ X * Y)
  have hLargeEq : (G.filter fun p => p ∣ X * Y) = (G.filter fun p => p ∣ X ∨ p ∣ Y) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hd⟩ => ⟨hp, (hPrime p (Finset.mem_filter.mp hp).1).dvd_mul.mp hd⟩,
      fun ⟨hp, hd⟩ => ⟨hp, (hPrime p (Finset.mem_filter.mp hp).1).dvd_mul.mpr hd⟩⟩
  rw [← hLargeEq]
  omega

#print axioms six_le_support_card_of_three_composites
#print axioms core45_far_four_large_seed_primes_of_composite

end OMA.Erdos1052Z11FarSevenLargeSeedCounts
