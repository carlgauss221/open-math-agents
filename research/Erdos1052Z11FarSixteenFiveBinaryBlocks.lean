import Erdos1052Z11FarSixteenSophieBlockCount
import Erdos1052Z11FarSixteenSaturatedSeeds
import Erdos1052Z11FarNineBinaryPrefixProduct
import Erdos1052Z11SaturatedBinaryOutsideLower
import Erdos1052Z11FarFourteenAbundanceClosure
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenFiveBinaryBlocks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarSixteenHalfIndexCounts (HasCoprimeSplit)
open OMA.Erdos1052Z11FarSixteenSophieBlockCount (core45_far_sixteen_sophie_half_index_counts)
open OMA.Erdos1052Z11FarSixteenSaturatedSeeds (core45_far_saturated_seed_blocks)
open OMA.Erdos1052Z11FarNineBinaryPrefixProduct (core45_far_nine_prefix_with_binary_product_of_five_large)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11SeparateLargeListFactors (separate_large_list_factors)
open OMA.Erdos1052Z11SaturatedBlockOutsideFactors (saturated_block_outside_factor)
open OMA.Erdos1052Z11SaturatedBinaryOutsideLower (saturated_binary_outside_lower)
open OMA.Erdos1052Z11SeedBlockBudget (seed_block_budget seed_blocks_cover_of_saturation)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11SophieBinarySeedQuotientChain (binary_seed_quotient_chain_with_sophie_large)
open OMA.Erdos1052Z11SophieCoprimeBinaryHalfFactors (core45_coprime_binary_half_blocks_with_sophie_large)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_product_bound from Erdos1052Z11FarFourteenAbundanceClosure
open private lower_of_two_pow_dvd from Erdos1052Z11LargeNonseedAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private half_index_count_ge_two_of_split from Erdos1052Z11FarSixteenSophieBlockCount
open private prime_power_of_no_coprime_split from Erdos1052Z11CoprimeBinaryHalfFactors

set_option maxRecDepth 15000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 5200

/-- Five large binary blocks would make all seven primes outside the
refined prefix too large to close its rational abundance gap. -/
theorem core45_far_no_five_large_binary_blocks {n b : ℕ} {A : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hACard : A.length = 5) (hALarge : ∀ a ∈ A, 10 ^ 751 < a) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let L : ℕ := 10 ^ 600
  let B : List ℕ := [Y]
  change T.card ≤ 16 → False
  intro hCount
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hYProd : B.prod = Y := by simp [B]
  have hYLarge : (10 : ℕ) ^ 264 < Y :=
    (by decide +kernel : (10 : ℕ) ^ 264 < (1 + 11 ^ 838) / 122).trans_le
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heLo) 1))
  have hBUse (a : ℕ) (ha : a ∈ B) : 10 ^ 264 < a := by
    simp only [B, List.mem_singleton] at ha
    simpa only [ha] using hYLarge
  have hABCard : A.length + B.length = 6 := by simp [hACard, B]
  obtain ⟨q, hqT, r, hrT, hqY, hrQ, hrNoX, hrNoY, hrPow, _⟩ :=
    core45_far_saturated_seed_blocks h hS hm4 he4 hb hCore hAbsent hAProd hYProd
      (fun a ha => (by decide +kernel : 2 ^ 1259 * (10 : ℕ) ^ 264 ≤ 10 ^ 751).trans_lt
        (hALarge a ha))
      hBUse hABCard (by omega : 2 ≤ A.length) hCount
  have hrLarge : L < r := lower_of_two_pow_dvd
    ((by decide +kernel : L + 1 < (2 : ℕ) ^ 2000).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))) hrPow
  have hqLarge : L ≤ q := by
    have hrLe := Nat.le_of_dvd (Nat.succ_pos q) hrQ
    omega
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hSeeds : X * Y ∣ ∏ p ∈ T, p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hAProdDiv : A.prod ∣ ∏ p ∈ T, p := by
    rw [hAProd]
    exact (dvd_mul_right X Y).trans hSeeds
  obtain ⟨H, hH, hHCard, hHBig⟩ := separate_large_list_factors (L := 10 ^ 39)
    hPrime hCount (by decide)
    (fun a ha => (by decide +kernel : ((10 : ℕ) ^ 39) ^ 16 ≤ 10 ^ 751).trans_lt (hALarge a ha))
    hAProdDiv
  obtain ⟨U, hU, hUCard, hUSmall, _, hUProd, hUFilter⟩ :=
    core45_far_nine_prefix_with_binary_product_of_five_large h hS hm4 he4 hb hCore hAbsent
      hCount hH (hHCard.trans hACard) (fun p hp => (hHBig p hp).2.le)
  have hrU : r ∉ U := fun hp => (hUSmall r hp).not_ge
    ((by decide : 134 * 10 ^ 26 ≤ L).trans hrLarge.le)
  have hqU : q ∉ U := fun hp => (hUSmall q hp).not_ge
    ((by decide : 134 * 10 ^ 26 ≤ L).trans hqLarge)
  have hrOut : r ∈ T \ U := Finset.mem_sdiff.mpr ⟨hrT, hrU⟩
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hd => hrNoX ((hAProd ▸ hd).trans hXDiv)
  have hrB : ¬ r ∣ B.prod := fun hd => hrNoY ((hYProd ▸ hd).trans hYDiv)
  have hqNe : q ≠ r := fun hEq => hrNoY ((hEq ▸ hqY).trans hYDiv)
  have hProdDiv : A.prod * B.prod ∣ ∏ p ∈ T, p := by rwa [hAProd, hYProd]
  have hUUpper : (∏ p ∈ U, p) ≤ 10 ^ 264 :=
    hUProd.trans (by decide +kernel)
  have hAUse (a : ℕ) (ha : a ∈ A) : (∏ p ∈ U, p) < a :=
    (hUUpper.trans (by decide +kernel : (10 : ℕ) ^ 264 ≤ 10 ^ 751)).trans_lt (hALarge a ha)
  have hBSlot (a : ℕ) (ha : a ∈ B) : (∏ p ∈ U, p) < a := hUUpper.trans_lt (hBUse a ha)
  have hSlots := seed_block_budget hU hPrime hrOut hrA hrB hProdDiv hAUse hBSlot
  change U.card + A.length + B.length + 1 ≤ T.card at hSlots
  have hExact : U.card + A.length + B.length + 1 = T.card := by omega
  have hSeed := seed_blocks_cover_of_saturation hU hPrime hrOut hrA hrB hProdDiv hAUse hBSlot hExact.ge
  let S := T.erase r
  have hUS : U ⊆ S := fun p hp => Finset.mem_erase.mpr ⟨fun hEq => hrU (hEq ▸ hp), hU hp⟩
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hSCard : (S \ U).card = (A ++ B).length := by
    rw [Finset.card_sdiff_of_subset hUS, show S = T.erase r from rfl,
      Finset.card_erase_of_mem hrT, List.length_append]
    change T.card - 1 - U.card = A.length + B.length
    omega
  have hSDiv : (A ++ B).prod ∣ ∏ p ∈ S, p := by
    rw [List.prod_append]
    have hCoprime : (A.prod * B.prod).Coprime r :=
      ((hPrime r hrT).coprime_iff_not_dvd.mpr (fun hd =>
        ((hPrime r hrT).dvd_mul.mp hd).elim hrA hrB)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p : ℕ => p) hrT]
    exact hProdDiv
  have hAppendLarge (a : ℕ) (ha : a ∈ A ++ B) : (∏ p ∈ U, p) < a :=
    (List.mem_append.mp ha).elim (hAUse a) (hBSlot a)
  have hFilter : (∏ p ∈ U.filter (· ∣ A.prod), p) ≤ 3 * 10 ^ 150 := by
    rw [hAProd]
    exact hUFilter
  have hABig (a : ℕ) (ha : a ∈ A) : L * (3 * 10 ^ 150) < a :=
    (by decide +kernel : L * (3 * 10 ^ 150) ≤ (10 : ℕ) ^ 751).trans_lt (hALarge a ha)
  have hBinaryBig := saturated_binary_outside_lower hUS hSPrime hSCard hSDiv hAppendLarge hFilter hABig
  have hYMem : Y ∈ A ++ B := List.mem_append_right _ (by simp [B])
  obtain ⟨q₀, _, _, _, hUniqueY⟩ :=
    saturated_block_outside_factor hUS hSPrime hSCard hSDiv hAppendLarge hYMem
  have hqS : q ∈ S \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqNe, hqT⟩, hqU⟩
  have hAll (p : ℕ) (hp : p ∈ T \ U) : L ≤ p := by
    by_cases hEq : p = r
    · exact hEq ▸ hrLarge.le
    have hpS : p ∈ S \ U := by
      obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, hpT⟩, hpU⟩
    have hDiv := hSeed p hpS
    rw [hYProd] at hDiv
    rcases (hPrime p (Finset.mem_sdiff.mp hp).1).dvd_mul.mp hDiv with hpA | hpY
    · exact (hBinaryBig p hpS hpA).le
    · have hpEq : p = q := (hUniqueY p hpS hpY).trans (hUniqueY q hqS hqY).symm
      exact hpEq ▸ hqLarge
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hSeven : (P \ D).card ≤ 7 := by
    rw [hAfter, Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 9
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, p) ≤ (10 : ℕ) ^ 567 := by
    rw [show D = C ∪ U from rfl, Finset.prod_union hDisjoint]
    exact (Nat.mul_le_mul (core_product_bound hb) hUProd).trans (by decide +kernel)
  have hmLarge : L ≤ 2 ^ m :=
    (by decide +kernel : L ≤ (2 : ℕ) ^ 2000).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have heLarge : L ≤ 11 ^ e :=
    (by decide +kernel : L ≤ (11 : ℕ) ^ 838).trans (Nat.pow_le_pow_right (by decide) heLo)
  exact no_abundance_balance_of_large_tail_at_seven (fun p hp => (hP p hp).1.pos)
    hDP hDen hSeven (fun p hp => hAll p (hAfter ▸ hp)) hmLarge heLarge
    (by decide +kernel) (abundance_eq_of_balance hP hBalance)

/-- The binary half-exponent is a prime power with exponent at most three. -/
theorem core45_far_sixteen_binary_half_prime_power {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      ¬ HasCoprimeSplit s ∧ s.primeFactorsList.length ≤ 3 ∧
        ∃ p : ℕ, p.Prime ∧ s = p ^ s.primeFactorsList.length := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  change T.card ≤ 16 → _
  intro hCount
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hs : 1 < s := by dsimp only [s]; omega
  have ht : 1 < t := by dsimp only [t]; omega
  have htLen := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil t).mpr ht)
  obtain ⟨hK, hKSplit, _⟩ :=
    core45_far_sixteen_sophie_half_index_counts h hS hm4 he4 hb hCore hAbsent hCount
  change s.primeFactorsList.length + t.primeFactorsList.length ≤ 5 at hK
  change (HasCoprimeSplit s → s.primeFactorsList.length + t.primeFactorsList.length ≤ 3) at hKSplit
  have hNoSplit : ¬ HasCoprimeSplit s := by
    intro hSplit
    have hsTwo := half_index_count_ge_two_of_split hSplit
    have hTotal := hKSplit hSplit
    have hsLen : s.primeFactorsList.length = 2 := by omega
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    obtain ⟨A, hLen, hLarge, hProd⟩ :=
      core45_coprime_binary_half_blocks_with_sophie_large h hS hm4 he4 hb hCore ha hd had hMul
    change A.length = s.primeFactorsList.length + 3 at hLen
    rw [hsLen] at hLen
    exact core45_far_no_five_large_binary_blocks h hS hm4 he4 hb hCore hAbsent hProd hLen hLarge hCount
  have hLen : s.primeFactorsList.length ≤ 3 := by
    by_contra! hGt
    have hsLen : s.primeFactorsList.length = 4 := by omega
    have hBinaryFactors (p : ℕ) (hp : p ∈ s.primeFactorsList) : Odd p ∧ 2503 ≤ p := by
      have hPrime := Nat.prime_of_mem_primeFactorsList hp
      have hLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hPrime
        (Nat.dvd_of_mem_primeFactorsList hp)
      exact ⟨hPrime.odd_of_ne_two (by omega), hLo⟩
    obtain ⟨A, hLen, hLarge, hFact⟩ :=
      binary_seed_quotient_chain_with_sophie_large hBinaryFactors ((Nat.primeFactorsList_ne_nil s).mpr hs)
    have hExp : 2 * s = m := by dsimp only [s, m]; omega
    rw [Nat.prod_primeFactorsList (by omega : s ≠ 0), hExp] at hFact
    have hProd : A.prod = (2 ^ m + 1) / 5 := by
      rw [hFact, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
    rw [hsLen] at hLen
    exact core45_far_no_five_large_binary_blocks h hS hm4 he4 hb hCore hAbsent hProd hLen hLarge hCount
  exact ⟨hNoSplit, hLen, prime_power_of_no_coprime_split hs hNoSplit⟩

end OMA.Erdos1052Z11FarSixteenFiveBinaryBlocks
