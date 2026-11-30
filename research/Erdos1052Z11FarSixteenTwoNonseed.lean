import Erdos1052Z11FarSixteenSaturatedSeeds
import Erdos1052Z11NearSaturatedBlockOutsideFactors
import Erdos1052Z11SupplierProductValuation
import Erdos1052Z11BinarySupplierProductObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenTwoNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_5006_and_half_prime_or_ge_12530018 core45_binary_half_prime_ge_2503)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (core45_large_nonseed_of_small_nine_prefix)
open OMA.Erdos1052Z11FarSixteenHalfIndexCounts (HasCoprimeSplit)
open OMA.Erdos1052Z11FarSixteenSaturatedSeeds (core45_far_small_eleven_binary_block_bound)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open OMA.Erdos1052Z11NearSaturatedBlockOutsideFactors (three_large_binary_factors_of_near_saturation)
open OMA.Erdos1052Z11SupplierProductValuation (supplier_product_bound)
open OMA.Erdos1052Z11BinarySupplierProductObstruction (binary_supplier_product_obstruction)
open OMA.Erdos1052Z11BinarySeedQuotientChain (binary_seed_quotient_chain)
open OMA.Erdos1052Z11CoprimeBinaryHalfFactors (core45_coprime_binary_half_blocks)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 2700

/-- The nine small primes, the nonseed exteriors and their simple suppliers in the two short eleven cases. -/
theorem core45_far_small_eleven_supplier_data {n b : ℕ} {A : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hALarge : ∀ a ∈ A, 10 ^ 264 < a) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 16 → ∃ U N : Finset ℕ,
      U ⊆ T \ N ∧ U.card = 9 ∧ (∏ p ∈ U, p) ≤ 10 ^ 264 ∧
      N ⊆ T ∧ 0 < N.card ∧ (∀ p ∈ T \ N, p.Prime) ∧
      (A ++ [Y]).prod ∣ (∏ p ∈ T \ N, p) ∧
      (∀ d ∈ A ++ [Y], (∏ p ∈ U, p) < d) ∧
      m ≤ (∑ r ∈ N, padicValNat 2 (r + 1)) + 1258 ∧
      (∀ r ∈ N, r.Prime ∧ r ≠ 2) ∧
      (∀ r ∈ N, ∃ q ∈ P, r ∣ q + 1) ∧
      (∀ q ∈ P \ N, q.Prime ∧ (q + 1 ≤ 2 ^ 1351 ∨ q ∣ 2 ^ m + 1)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨U, hU, hUCard, hSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  let N := (T \ U).filter (fun r => ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e)
  let S := T \ N
  have hN : N ⊆ T \ U := Finset.filter_subset _ _
  have hNT : N ⊆ T := hN.trans Finset.sdiff_subset
  have hUS : U ⊆ S := fun p hp =>
    Finset.mem_sdiff.mpr ⟨hU hp, fun hpN => (Finset.mem_sdiff.mp (hN hpN)).2 hp⟩
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_sdiff.mp hp).1
  obtain ⟨r, hr, _, hrB, hrF⟩ :=
    core45_large_nonseed_of_small_nine_prefix h hS hm4 he4 hb hCore hCount hU hUCard hSmall
  have hrN : r ∈ N := Finset.mem_filter.mpr ⟨hr, hrB, hrF⟩
  have hNPos : 0 < N.card := Finset.card_pos.mpr ⟨r, hrN⟩
  have hUProd := nine_short_primes_product_le hUCard hSmall
  have hYLarge : (10 : ℕ) ^ 264 < Y := by
    change e = 382 ∨ e = 386 at heSmall
    dsimp only [Y]
    rcases heSmall with he | he <;> rw [he] <;> decide +kernel
  have hXFull : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYFull : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hTProd : X * Y ∣ ∏ p ∈ T, p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hCoprime : (X * Y).Coprime (∏ p ∈ N, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    have hNo := (Finset.mem_filter.mp hp).2
    apply ((hPrime p (hNT hp)).coprime_iff_not_dvd.mpr ?_).symm
    intro hpDiv
    rcases (hPrime p (hNT hp)).dvd_mul.mp hpDiv with hpX | hpY
    · exact hNo.1 (hpX.trans hXFull)
    · exact hNo.2 (hpY.trans hYFull)
  have hSProd : X * Y ∣ ∏ p ∈ S, p := by
    apply hCoprime.dvd_of_dvd_mul_right
    rw [show S = T \ N from rfl, Finset.prod_sdiff hNT]
    exact hTProd
  let D := A ++ [Y]
  have hProdD : D.prod ∣ ∏ p ∈ S, p := by
    simpa only [D, List.prod_append, List.prod_cons, List.prod_nil, mul_one, hAProd] using hSProd
  have hD (p : ℕ) (hp : p ∈ D) : (∏ p ∈ U, p) < p := by
    rcases List.mem_append.mp hp with hpA | hpY
    · exact hUProd.trans_lt (hALarge p hpA)
    · rw [List.mem_singleton.mp hpY]
      exact hUProd.trans_lt hYLarge
  have hSumU : (∑ p ∈ U, w p) ≤ 873 := by
    calc
      (∑ p ∈ U, w p) ≤ ∑ _p ∈ U, 97 :=
        Finset.sum_le_sum fun p hp =>
          binary_weight_le_of_bound (hSmall p hp) (by decide +kernel)
      _ = 873 := by simp [hUCard]
  have hwOther (p : ℕ) (hp : p ∈ (T \ U) \ N) : w p = 1 := by
    have hpT := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hpT).1
    have hSome : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      by_contra! hAbsent
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hAbsent⟩)
    rcases hSome with hpB | hpF
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpB
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hpF)
  have hOtherCard : ((T \ U) \ N).card ≤ 6 := by
    have hOne := Finset.card_sdiff_add_card_eq_card hU
    have hTwo := Finset.card_sdiff_add_card_eq_card hN
    change (T \ U).card + U.card = T.card at hOne
    change ((T \ U) \ N).card + N.card = (T \ U).card at hTwo
    omega
  have hOther : (∑ p ∈ (T \ U) \ N, w p) ≤ 6 := by
    calc
      (∑ p ∈ (T \ U) \ N, w p) = ∑ _p ∈ (T \ U) \ N, 1 := Finset.sum_congr rfl hwOther
      _ ≤ 6 := by simpa using hOtherCard
  let W := ∑ r ∈ N, w r
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCoreP
  rw [← Finset.sum_sdiff hU, ← Finset.sum_sdiff hN] at hVal
  change m = (∑ p ∈ (T \ U) \ N, w p) + W + (∑ p ∈ U, w p) + 379 at hVal
  have hW : m ≤ W + 1258 := by omega
  have hNP : N ⊆ P := hNT.trans Finset.sdiff_subset
  have hSource (r : ℕ) (hr : r ∈ N) : ∃ q ∈ P, r ∣ q + 1 := by
    have hrDiv : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
      rw [hBalance]
      exact (Finset.dvd_prod_of_mem (fun p => p) (hNP hr)).mul_left _
    have hrPrime := hPrime r (hNT hr)
    have hSeeds := (Finset.mem_filter.mp hr).2
    have hSucc := (hrPrime.dvd_mul.mp hrDiv).resolve_left
      (fun hDiv => (hrPrime.dvd_mul.mp hDiv).elim hSeeds.1 hSeeds.2)
    exact (hrPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hSucc
  have hYUpper : (1 + 11 ^ e) + 1 ≤ (2 : ℕ) ^ 1351 := by
    change e = 382 ∨ e = 386 at heSmall
    rcases heSmall with he | he <;> rw [he] <;> decide +kernel
  have hCoreSmall : ∀ b ∈ partners, ∀ q ∈ coreWith2179742219647188991 b, q < 10 ^ 39 := by
    decide +kernel
  have hCoreCut : (10 : ℕ) ^ 39 ≤ 2 ^ 1351 := by decide +kernel
  have hUCut : (180000000000000000000000000000 : ℕ) ≤ 2 ^ 1351 := by decide +kernel
  have hQ (q : ℕ) (hq : q ∈ P \ N) : q.Prime ∧ (q + 1 ≤ 2 ^ 1351 ∨ q ∣ 2 ^ m + 1) := by
    obtain ⟨hqP, hqN⟩ := Finset.mem_sdiff.mp hq
    refine ⟨(hP q hqP).1, ?_⟩
    by_cases hqC : q ∈ C
    · exact Or.inl ((Nat.succ_le_of_lt (hCoreSmall b hb q hqC)).trans hCoreCut)
    have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hqP, hqC⟩
    by_cases hqU : q ∈ U
    · exact Or.inl ((Nat.succ_le_of_lt (hSmall q hqU)).trans hUCut)
    by_cases hqX : q ∣ 2 ^ m + 1
    · exact Or.inr hqX
    · have hqY : q ∣ 1 + 11 ^ e := by
        by_contra hqY
        exact hqN (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqT, hqU⟩, hqX, hqY⟩)
      exact Or.inl ((Nat.succ_le_succ (Nat.le_of_dvd (by positivity) hqY)).trans hYUpper)
  exact ⟨U, N, hUS, hUCard, hUProd, hNT, hNPos, hSPrime, hProdD, hD,
    hW, (fun p hp => hP p (hNP hp)), hSource, hQ⟩

/-- In both far profiles the short eleven seed and at most two nonseed
suppliers exclude four binary blocks of the stated size. -/
theorem core45_far_small_eleven_three_binary_blocks {n b : ℕ} {A : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hALarge : ∀ a ∈ A, 2 ^ 2615 * 10 ^ 264 < a) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → A.length ≤ 3 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let Y := (1 + 11 ^ n.factorization 11) / 122
  change T.card ≤ 16 → A.length ≤ 3
  intro hCount
  by_contra! hMany
  have hBlockScale : (2 : ℕ) ^ 1259 * 10 ^ 264 ≤ 2 ^ 2615 * 10 ^ 264 := by decide +kernel
  have hCap := core45_far_small_eleven_binary_block_bound h hS hm4 he4 hb hCore hAbsent heSmall
    hAProd (fun a ha => hBlockScale.trans_lt (hALarge a ha)) hCount
  have hFour : A.length = 4 := by omega
  have hScale : (10 : ℕ) ^ 264 ≤ 2 ^ 2615 * 10 ^ 264 := by decide +kernel
  obtain ⟨U, N, hUS, hUCard, hUProd, hNT, hNPos, hSPrime, hProdD, hD,
    hW, hNPrime, hSource, hQ⟩ :=
    core45_far_small_eleven_supplier_data h hS hm4 he4 hb hCore hAbsent heSmall
      hAProd (fun a ha => hScale.trans_lt (hALarge a ha)) hCount
  let S := T \ N
  let D := A ++ [Y]
  let W := ∑ r ∈ N, padicValNat 2 (r + 1)
  change U ⊆ S at hUS
  change (∀ p ∈ S, p.Prime) at hSPrime
  change D.prod ∣ ∏ p ∈ S, p at hProdD
  change (∀ d ∈ D, (∏ p ∈ U, p) < d) at hD
  have hLen : D.length = 5 := by simp [D, hFour]
  have hAL (p : ℕ) (hp : p ∈ A) : 2 ^ 2615 * (∏ p ∈ U, p) < p :=
    (Nat.mul_le_mul_left _ hUProd).trans_lt (hALarge p hp)
  obtain ⟨V, hV, hVCard, _⟩ := separate_list_factors_outside_prefix hUS hSPrime hProdD hD
  have hFive := Finset.card_le_card hV
  rw [hVCard, hLen] at hFive
  have hTSplit := Finset.card_sdiff_add_card_eq_card hNT
  change S.card + N.card = T.card at hTSplit
  have hSSplit := Finset.card_sdiff_add_card_eq_card hUS
  have hFew : N.card ≤ 2 := by omega
  have hAlmost : (S \ U).card ≤ D.length + 1 := by omega
  obtain ⟨G, hG, hGCard, hGInfo⟩ :=
    three_large_binary_factors_of_near_saturation (A := A) (B := [Y]) (L := 2 ^ 2615)
      hUS hSPrime hAlmost hProdD hD hAL hFour.ge
  obtain ⟨F, hF, hFSize, hLower⟩ :=
    supplier_product_bound hNPrime hSource
  have hFCard := hFSize.trans hFew
  have hLower' : (2 : ℕ) ^ W ≤ 4 * ∏ q ∈ F, (q + 1) :=
    hLower.trans (Nat.mul_le_mul_right _ (by
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using Nat.pow_le_pow_right Nat.zero_lt_two hFew))
  have hNotSubset : ¬ G ⊆ F := fun hSub =>
    (by omega : ¬ G.card ≤ F.card) (Finset.card_le_card hSub)
  obtain ⟨a, ha, haNot⟩ := Finset.not_subset.mp hNotSubset
  have haPrime := hSPrime a (Finset.mem_sdiff.mp (hG ha)).1
  have haDiv : a ∣ 2 ^ m + 1 := ((hAProd ▸ (hGInfo a ha).1).trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  exact binary_supplier_product_obstruction hFCard hmLo hW hLower' (fun q hq => hQ q (hF hq)) haPrime haNot
    (hGInfo a ha).2.le haDiv

/-- The two small eleven exponents allow at most three binary half-index
prime factors, or at most two when the half-index has a coprime split. -/
theorem core45_far_small_eleven_half_at_most_three {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      s.primeFactorsList.length ≤ 3 ∧ (HasCoprimeSplit s → s.primeFactorsList.length ≤ 2) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let m := padicValNat 2 n
  let s := m / 2
  change (P \ coreWith2179742219647188991 b).card ≤ 16 →
    s.primeFactorsList.length ≤ 3 ∧ (HasCoprimeSplit s → s.primeFactorsList.length ≤ 2)
  intro hCount
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsNonzero : s ≠ 0 := by dsimp only [s]; omega
  have hsExp : 2 * s = m := by dsimp only [s, m]; omega
  have hIndex (p : ℕ) (hp : p ∈ s.primeFactorsList) : Odd p ∧ 2503 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hPrime
      (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLo⟩
  have hSize : (2 : ℕ) ^ 2615 * 10 ^ 264 < (10 ^ 107) ^ 14 := by decide +kernel
  obtain ⟨A, hLen, hLarge, hSeed⟩ := binary_seed_quotient_chain hIndex
  have hAProd : A.prod = (2 ^ m + 1) / 5 := by
    rw [Nat.prod_primeFactorsList hsNonzero, hsExp] at hSeed
    rw [hSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  constructor
  · rw [← hLen]
    exact core45_far_small_eleven_three_binary_blocks h hS hm4 he4 hb hCore hAbsent he
      hAProd (fun a ha => hSize.trans (hLarge a ha)) hCount
  · rintro ⟨a, d, ha, hd, had, hMul⟩
    obtain ⟨B, hLen, hLarge, hProd⟩ :=
      core45_coprime_binary_half_blocks h hS hm4 he4 hb hCore ha hd had hMul
    have hBound := core45_far_small_eleven_three_binary_blocks h hS hm4 he4 hb hCore hAbsent he
      hProd (fun p hp => hSize.trans (hLarge p hp)) hCount
    change B.length = s.primeFactorsList.length + 1 at hLen
    omega

end OMA.Erdos1052Z11FarSixteenTwoNonseed
