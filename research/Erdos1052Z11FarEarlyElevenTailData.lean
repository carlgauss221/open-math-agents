import Erdos1052Z11SixLargeEarlyElevenSupport
import Erdos1052Z11EarlyElevenBinaryIndices
import Erdos1052Z11EarlyFarSeedPrefixExclusion
import Erdos1052Z11EarlyBinarySophieComposites
import Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11FarEarlyElevenPairChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEarlyElevenTailData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeEarlyElevenSupport (core45_early_eleven_large_support_profile)
open OMA.Erdos1052Z11EarlyElevenBinaryIndices
  (core45_early_binary_indices_at_six_large early_normalized_eleven_seed_composite)
open OMA.Erdos1052Z11EarlyFarSeedPrefixExclusion
  (early_far_prime_not_dvd_eleven early_far_prime_not_dvd_binary)
open OMA.Erdos1052Z11EarlyBinarySophieComposites
  (binary_sophie_plus_composite_at_3041 early_binary_sophie_composite_blocks)
open OMA.Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
  (binary_blocks_have_one_large_each small_prime_of_composite_with_one_large
    three_distinct_small_primes_of_composite_seed_blocks)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarEarlyElevenPairChecks (earlyElevenRootCap)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private weight_bound_of_prefix from Erdos1052Z11SixLargeNormalizedElevenChain

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 10000

private theorem early_eleven_root_bound {e : ℕ}
    (he : e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ)) :
    ((1 + 11 ^ e) / 122) / 25364273089539473407 + 1 ≤ 2 ^ earlyElevenRootCap e :=
  (by decide +kernel : ∀ k ∈ ({838, 842, 898, 914, 1006} : Finset ℕ),
    ((1 + 11 ^ k) / 122) / 25364273089539473407 + 1 ≤ 2 ^ earlyElevenRootCap k) e he

private theorem weight_after_far_seed_set {S U K : Finset ℕ}
    (hU : U ⊆ S) (hCard : S.card ≤ 12) (hCut : ∀ p ∈ S, p ≤ 10 ^ 45)
    (hK : K ⊆ S \ U) (hWeight : ∀ p ∈ K, padicValNat 2 (p + 1) = 1) :
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤
      (∑ p ∈ U, padicValNat 2 (p + 1)) + K.card + (12 - (U.card + K.card)) * 149 := by
  let W (p : ℕ) := padicValNat 2 (p + 1)
  have hV : U ∪ K ⊆ S := Finset.union_subset hU
    (fun _ hp => (Finset.mem_sdiff.mp (hK hp)).1)
  have hDisj : Disjoint U K := Finset.disjoint_left.mpr fun p hpU hpK =>
    (Finset.mem_sdiff.mp (hK hpK)).2 hpU
  have hSumK : (∑ p ∈ K, W p) = K.card := by
    calc
      _ = ∑ _p ∈ K, (1 : ℕ) := Finset.sum_congr rfl (fun p hp => hWeight p hp)
      _ = _ := by simp
  have hBound := weight_bound_of_prefix hV hCard hCut
  change (∑ p ∈ S, W p) ≤ (∑ p ∈ U ∪ K, W p) + (12 - (U ∪ K).card) * 149 at hBound
  rw [Finset.sum_union hDisj, hSumK, Finset.card_union_of_disjoint hDisj] at hBound
  exact hBound

/-- In the far early window, the unique large eleven divisor has a bounded
successor, and the seed divisors outside the nine-prime prefix bound the small weight. -/
theorem core45_far_early_eleven_tail_data {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (heHi : n.factorization 11 ≤ 1034) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ y ∈ G, y ∣ Y ∧ (∀ z ∈ G, z ∣ Y → z = y) ∧ y + 1 ≤ 2 ^ earlyElevenRootCap e ∧
        (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ (if m / 2 = 3041 then 718 else 570) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let W (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 6 →
    ∃ y ∈ G, y ∣ Y ∧ (∀ z ∈ G, z ∣ Y → z = y) ∧ y + 1 ≤ 2 ^ earlyElevenRootCap e ∧
      (∑ p ∈ S, W p) ≤ (if s = 3041 then 718 else 570)
  intro hCount hG
  obtain ⟨heMem, _, hBCard, hECard, _⟩ :=
    core45_early_eleven_large_support_profile h hS hm4 he4 hb hCore heHi hCount hG
  change e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ) at heMem
  change (G.filter (fun p => p ∣ X)).card = 2 at hBCard
  change (G.filter (fun p => p ∣ Y)).card = 1 at hECard
  have hsMem := core45_early_binary_indices_at_six_large h hS hm4 he4 hb hCore hCount hG heHi
  have hmEven : 2 * s = m := by dsimp only [s, m]; omega
  obtain ⟨U, hU, hUCard, hUWeight, hUCatalog⟩ :=
    core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
  change (∑ p ∈ U, W p) ≤ 567 at hUWeight
  obtain ⟨hSCard, hSProd⟩ := core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hNeTwo (p : ℕ) (hp : p ∈ T) : p ≠ 2 :=
    (Finset.mem_erase.mp (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1)).1
  have hNoX (p : ℕ) (hp : p ∈ U) : ¬ p ∣ X := by
    dsimp only [X]
    rw [← hmEven]
    exact early_far_prime_not_dvd_binary (hUCatalog p hp) hsMem
      (hPrime p (Finset.mem_filter.mp (hU hp)).1)
  have hNoY (p : ℕ) (hp : p ∈ U) : ¬ p ∣ Y :=
    early_far_prime_not_dvd_eleven (hUCatalog p hp) heMem
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprime
  have hYDvd : Y ∣ ∏ q ∈ T, q := (dvd_mul_left Y X).trans hXY
  obtain ⟨hYOne, hYComposite⟩ := early_normalized_eleven_seed_composite heMem
  obtain ⟨pY, hpYS, hpYDvd⟩ :=
    small_prime_of_composite_with_one_large hPrime hYOne hYComposite hYDvd hECard
  have hpYT := (Finset.mem_filter.mp hpYS).1
  have h122 : 122 ∣ 1 + 11 ^ e :=
    (by decide +kernel : ∀ k ∈ ({838, 842, 898, 914, 1006} : Finset ℕ), 122 ∣ 1 + 11 ^ k) e heMem
  have hWeightX (p : ℕ) (hpS : p ∈ S) (hpX : p ∣ X) : W p = 1 := by
    have hpT := (Finset.mem_filter.mp hpS).1
    have hpRaw : p ∣ 2 ^ m + 1 := hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact binary_weight_of_even_seed (hPrime p hpT) (hNeTwo p hpT) (by omega : m % 2 = 0) hpRaw
  have hWeightY (p : ℕ) (hpS : p ∈ S) (hpY : p ∣ Y) : W p = 1 := by
    have hpT := (Finset.mem_filter.mp hpS).1
    have hpRaw : p ∣ 11 ^ e + 1 := by
      simpa only [Nat.add_comm] using hpY.trans (Nat.div_dvd_of_dvd h122)
    have heMod : e % 4 = 2 := he4
    exact binary_weight_of_even_seed (hPrime p hpT) (hNeTwo p hpT) (by omega : e % 2 = 0) hpRaw
  have hOutX (p : ℕ) (hpS : p ∈ S) (hpX : p ∣ X) : p ∈ S \ U :=
    Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hNoX p hpU hpX⟩
  have hOutY (p : ℕ) (hpS : p ∈ S) (hpY : p ∣ Y) : p ∈ S \ U :=
    Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hNoY p hpU hpY⟩
  have hCut (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hp).2
  have hSmallWeight : (∑ p ∈ S, W p) ≤ (if s = 3041 then 718 else 570) := by
    by_cases hs : s = 3041
    · rw [if_pos hs]
      have hmEq : m = 6082 := by omega
      obtain ⟨A, B, hAB, hALarge, hBLarge, hAComp⟩ := binary_sophie_plus_composite_at_3041
      have hX : A * B = X := by simpa only [X, hmEq] using hAB
      have hABDvd : A * B ∣ ∏ p ∈ T, p := hX.symm ▸ (dvd_mul_right X Y).trans hXY
      have hABCard : (G.filter (fun p => p ∣ A * B)).card = 2 := by simpa only [hX] using hBCard
      obtain ⟨hACard, _⟩ :=
        binary_blocks_have_one_large_each hPrime hABDvd hSProd hALarge hBLarge hABCard
      obtain ⟨pA, hpAS, hpADvd⟩ := small_prime_of_composite_with_one_large hPrime
        ((by decide : (1 : ℕ) ≤ 10 ^ 361).trans_lt hALarge) hAComp
        ((dvd_mul_right A B).trans hABDvd) hACard
      have hpAX : pA ∣ X := hX ▸ hpADvd.trans (dvd_mul_right A B)
      have hpNe : pA ≠ pY := fun hEq =>
        (hPrime pA (Finset.mem_filter.mp hpAS).1).coprime_iff_not_dvd.mp
          (hCoprime.coprime_dvd_left hpAX) (hEq.symm ▸ hpYDvd)
      have hPair : ({pA, pY} : Finset ℕ) ⊆ S \ U := Finset.insert_subset (hOutX pA hpAS hpAX)
        (Finset.singleton_subset_iff.mpr (hOutY pY hpYS hpYDvd))
      have hPairWeight : ∀ p ∈ ({pA, pY} : Finset ℕ), W p = 1 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hEq | hEq
        · subst p
          exact hWeightX pA hpAS hpAX
        · subst p
          exact hWeightY pY hpYS hpYDvd
      have hBound := weight_after_far_seed_set hU hSCard hCut hPair hPairWeight
      rw [hUCard, Finset.card_pair hpNe] at hBound
      change (∑ p ∈ S, W p) ≤ (∑ p ∈ U, W p) + 2 + 149 at hBound
      exact hBound.trans (Nat.add_le_add_right (Nat.add_le_add_right hUWeight 2) 149)
    · rw [if_neg hs]
      obtain ⟨A, B, hAB, hALarge, hBLarge, hAComp, hBComp⟩ := early_binary_sophie_composite_blocks hsMem hs
      have hX : A * B = X := by
        dsimp only [X]
        rwa [← hmEven]
      have hABDvd : A * B * Y ∣ ∏ p ∈ T, p := hX.symm ▸ hXY
      have hABCard : (G.filter (fun p => p ∣ A * B)).card = 2 := by simpa only [hX] using hBCard
      obtain ⟨pA, hpAS, pB, hpBS, qY, hqYS, hpADvd, hpBDvd, hqYDvd, hpAB, hpAY, hpBY⟩ :=
        three_distinct_small_primes_of_composite_seed_blocks hPrime hABDvd hSProd
          hALarge hBLarge hAComp hBComp hYComposite hYOne hABCard hECard
      have hpAX : pA ∣ X := hX ▸ hpADvd.trans (dvd_mul_right A B)
      have hpBX : pB ∣ X := hX ▸ hpBDvd.trans (dvd_mul_left B A)
      have hTriple : ({pA, pB, qY} : Finset ℕ) ⊆ S \ U :=
        Finset.insert_subset (hOutX pA hpAS hpAX)
          (Finset.insert_subset (hOutX pB hpBS hpBX) (Finset.singleton_subset_iff.mpr (hOutY qY hqYS hqYDvd)))
      have hTripleWeight : ∀ p ∈ ({pA, pB, qY} : Finset ℕ), W p = 1 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hEq | hEq | hEq
        · subst p
          exact hWeightX pA hpAS hpAX
        · subst p
          exact hWeightX pB hpBS hpBX
        · subst p
          exact hWeightY qY hqYS hqYDvd
      have hTripleCard : ({pA, pB, qY} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hpAB, hpAY]), Finset.card_pair hpBY]
      have hBound := weight_after_far_seed_set hU hSCard hCut hTriple hTripleWeight
      rw [hUCard, hTripleCard] at hBound
      change (∑ p ∈ S, W p) ≤ (∑ p ∈ U, W p) + 3 at hBound
      exact hBound.trans (Nat.add_le_add_right hUWeight 3)
  obtain ⟨y, hYSupport⟩ := Finset.card_eq_one.mp hECard
  have hyMember : y ∈ G.filter (fun p => p ∣ Y) :=
    hYSupport.symm ▸ Finset.mem_singleton_self y
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyMember
  have hUnique (z : ℕ) (hzG : z ∈ G) (hzY : z ∣ Y) : z = y := by
    have hzMem : z ∈ G.filter (fun p => p ∣ Y) := Finset.mem_filter.mpr ⟨hzG, hzY⟩
    exact Finset.mem_singleton.mp (hYSupport ▸ hzMem)
  have hpYFloor : 25364273089539473407 ≤ pY := le_of_not_gt fun hLow =>
    (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore
      (hPrime pY hpYT).one_lt hLow).2 hpYDvd
  have hyPrime := hPrime y (Finset.mem_filter.mp hyG).1
  have hpYNe : pY ≠ y := ((hCut pY hpYS).trans_lt (Finset.mem_filter.mp hyG).2).ne
  have hpYCoprime : pY.Coprime y := (hPrime pY hpYT).coprime_iff_not_dvd.mpr
    (fun hDiv => hpYNe ((Nat.prime_dvd_prime_iff_eq (hPrime pY hpYT) hyPrime).mp hDiv))
  have hPairDvd : pY * y ∣ Y := hpYCoprime.mul_dvd_of_dvd_of_dvd hpYDvd hyY
  have hyMul : y * 25364273089539473407 ≤ Y := calc
    _ ≤ y * pY := Nat.mul_le_mul_left y hpYFloor
    _ = pY * y := Nat.mul_comm _ _
    _ ≤ Y := Nat.le_of_dvd (Nat.zero_lt_of_lt hYOne) hPairDvd
  have hyQuotient : y ≤ Y / 25364273089539473407 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (25364273089539473407 : ℕ))).mpr hyMul
  have hyCap : y + 1 ≤ 2 ^ earlyElevenRootCap e :=
    (Nat.add_le_add_right hyQuotient 1).trans (early_eleven_root_bound heMem)
  exact ⟨y, hyG, hyY, hUnique, hyCap, hSmallWeight⟩

#print axioms core45_far_early_eleven_tail_data

end OMA.Erdos1052Z11FarEarlyElevenTailData
