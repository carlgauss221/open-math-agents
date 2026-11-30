import Erdos1052Z11FarSixteenFourSeedBlocks
import Erdos1052Z11FarElevenPrefixFromFourBlocks
import Erdos1052Z11Core45ReducedDenominator
import Mathlib.Data.List.Prime
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenSquareHalfBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open Erdos1052ElevenResidueData (prime_between_191_and_419)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11FarSixteenRelativeSeedBound (core45_far_sixteen_relative_seed_bound)
open OMA.Erdos1052Z11FarSixteenFourSeedBlocks (core45_far_sixteen_half_index_pairs)
open OMA.Erdos1052Z11FarElevenPrefixFromFourBlocks (core45_far_eleven_prefix_with_binary_product_from_four_blocks)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SeedBlockBudget (seed_block_budget seed_blocks_cover_of_saturation)
open OMA.Erdos1052Z11SaturatedBlockOutsideFactors (saturated_block_outside_factor)
open OMA.Erdos1052Z11SaturatedBinaryOutsideLower (saturated_binary_outside_lower)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ElevenSeedQuotientChain (eleven_seed_quotient_chain_806)
open OMA.Erdos1052Z11SophieBinarySeedQuotientChain (binary_seed_quotient_chain_with_sophie_large)
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private W from Erdos1052Z11Without240283
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 15000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 5000

/-- With four seed blocks the binary factors need only clear the product of
the binary part of the prefix. The reduced denominator then suffices. -/
theorem core45_far_four_mixed_seed_blocks_impossible {n b : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 10 ^ 751 < a) (hBLarge : ∀ a ∈ B, 10 ^ 806 < a)
    (hLen : A.length + B.length = 4) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 10 ^ 502
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 16 → False
  intro hCount
  obtain ⟨U, hU, hUCard, _, hUWeight, hUProd, hUBinary⟩ :=
    core45_far_eleven_prefix_with_binary_product_from_four_blocks h hS hm4 he4 hb hCore hAbsent hAProd hBProd
      (fun a ha => (by decide +kernel : (5 : ℕ) * 10 ^ 395 ≤ 10 ^ 751).trans_lt (hALarge a ha))
      (fun a ha => (by decide +kernel : (5 : ℕ) * 10 ^ 395 ≤ 10 ^ 806).trans_lt (hBLarge a ha))
      hLen hCount
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTailCard : (T \ U).card ≤ 5 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 11
  obtain ⟨r, hrOut, _, hrNoX, hrNoY, _⟩ :=
    nonseed_after_prefix_of_budget (k := 5) (L := 1) hP hBalance hm4 he4 hb hCP
      hU hTailCard hUWeight (by omega) (by decide)
  change r ∈ T \ U at hrOut
  obtain ⟨hrT, hrU⟩ := Finset.mem_sdiff.mp hrOut
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hXDiv : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : (1 + 11 ^ e) / 122 ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hd => hrNoX ((hAProd ▸ hd).trans hXDiv)
  have hrB : ¬ r ∣ B.prod := fun hd => hrNoY ((hBProd ▸ hd).trans hYDiv)
  have hProdDiv : A.prod * B.prod ∣ ∏ p ∈ T, p := by
    rw [hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hAUse (a : ℕ) (ha : a ∈ A) : (∏ p ∈ U, p) < a :=
    (hUProd.trans (by decide +kernel : (10 : ℕ) ^ 304 ≤ 10 ^ 751)).trans_lt (hALarge a ha)
  have hBUse (a : ℕ) (ha : a ∈ B) : (∏ p ∈ U, p) < a :=
    (hUProd.trans (by decide +kernel : (10 : ℕ) ^ 304 ≤ 10 ^ 806)).trans_lt (hBLarge a ha)
  have hSlots := seed_block_budget hU hPrime hrOut hrA hrB hProdDiv hAUse hBUse
  change U.card + A.length + B.length + 1 ≤ T.card at hSlots
  have hExact : U.card + A.length + B.length + 1 = T.card := by omega
  have hSeed := seed_blocks_cover_of_saturation hU hPrime hrOut hrA hrB hProdDiv hAUse hBUse hExact.ge
  let S := T.erase r
  let R := S \ U
  have hUS : U ⊆ S := Finset.subset_erase.mpr ⟨hU, hrU⟩
  have hErase : S.card + 1 = T.card := Finset.card_erase_add_one hrT
  have hRCard : R.card = 4 := by
    have hRC := Finset.card_sdiff_add_card_eq_card hUS
    change R.card + U.card = S.card at hRC
    omega
  have hSCard : (S \ U).card = (A ++ B).length := by rw [List.length_append, hLen]; exact hRCard
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hSDiv : (A ++ B).prod ∣ ∏ p ∈ S, p := by
    rw [List.prod_append]
    have hCoprime : (A.prod * B.prod).Coprime r :=
      ((hPrime r hrT).coprime_iff_not_dvd.mpr (fun hd =>
        ((hPrime r hrT).dvd_mul.mp hd).elim hrA hrB)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p : ℕ => p) hrT]
    exact hProdDiv
  have hSeedWeight (p : ℕ) (hp : p ∈ R) : w p = 1 := by
    have hpT := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1
    obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hpT).1
    rcases hpPrime.dvd_mul.mp (hSeed p hp) with hpA | hpB
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        ((hAProd ▸ hpA).trans hXDiv)
    · have hd : p ∣ 11 ^ e + 1 := by
        simpa only [Nat.add_comm] using ((hBProd ▸ hpB).trans hYDiv)
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hd
  have hSumR : (∑ p ∈ R, w p) = 4 := by
    calc
      _ = ∑ _p ∈ R, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
      _ = 4 := by simp [hRCard]
  have hVal := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  change m = (∑ p ∈ T, w p) + 379 at hVal
  rw [← Finset.sum_erase_add T w hrT] at hVal
  change m = (∑ p ∈ S, w p) + w r + 379 at hVal
  rw [← Finset.sum_sdiff hUS] at hVal
  change m = (∑ p ∈ R, w p) + (∑ p ∈ U, w p) + w r + 379 at hVal
  rw [hSumR] at hVal
  have hrWeight : 3000 ≤ w r := by
    change (∑ p ∈ U, w p) ≤ 1004 at hUWeight
    omega
  have hrBig : L < r := lower_of_two_pow_dvd
    (by decide +kernel : L + 1 < (2 : ℕ) ^ 3000) (two_pow_dvd_of_binary_weight hrWeight)
  have hAppend (a : ℕ) (ha : a ∈ A ++ B) : (∏ p ∈ U, p) < a :=
    (List.mem_append.mp ha).elim (hAUse a) (hBUse a)
  have hFilter : (∏ p ∈ U.filter (· ∣ A.prod), p) ≤ 8 * 10 ^ 239 := by
    rw [hAProd]
    exact hUBinary
  have hBinaryBig := saturated_binary_outside_lower hUS hSPrime hSCard hSDiv hAppend hFilter
    (fun a ha => (by decide +kernel : L * (8 * 10 ^ 239) ≤ 10 ^ 751).trans_lt (hALarge a ha))
  have hRestBig (p : ℕ) (hp : p ∈ R) : L < p := by
    have hpPrime := hSPrime p (Finset.mem_sdiff.mp hp).1
    rcases hpPrime.dvd_mul.mp (hSeed p hp) with hpA | hpB
    · exact hBinaryBig p hp hpA
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpPrime)).mp hpB
    obtain ⟨q, hq, _, haDiv, hUnique⟩ := saturated_block_outside_factor hUS hSPrime hSCard hSDiv
      hAppend (List.mem_append_right _ ha)
    have hEq : p = q := hUnique p hp hpa
    have hLower : L * (∏ z ∈ U, z) < a :=
      ((Nat.mul_le_mul_left L hUProd).trans (by decide +kernel : L * 10 ^ 304 ≤ 10 ^ 806)).trans_lt
        (hBLarge a ha)
    have hProdPos : 0 < ∏ z ∈ U, z := Finset.prod_pos fun z hz => (hSPrime z (hUS hz)).pos
    have hBound := Nat.le_of_dvd (Nat.mul_pos (hSPrime q (Finset.mem_sdiff.mp hq).1).pos hProdPos) haDiv
    rw [hEq]
    exact Nat.lt_of_mul_lt_mul_right (hLower.trans_le hBound)
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hBig (p : ℕ) (hp : p ∈ P \ D) : L ≤ p := by
    rw [hAfter] at hp
    by_cases heq : p = r
    · exact heq ▸ hrBig.le
    obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hp
    exact (hRestBig p (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨heq, hpT⟩, hpU⟩)).le
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, W p).den ≤ 10 ^ 498 :=
    core45_prefix_reduced_den_le hb hDisjoint (fun p hp => (hSPrime p (hUS hp)).pos) hUProd
  have hmBig : L ≤ 2 ^ m := (by decide +kernel : L ≤ (2 : ℕ) ^ 3000).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have heBig : L ≤ 11 ^ e := (by decide +kernel : L ≤ (11 : ℕ) ^ 838).trans
    (Nat.pow_le_pow_right (by decide) heLo)
  exact no_abundance_balance_of_large_tail_at_seven_reduced (fun p hp => (hP p hp).1.pos) hDP hDen
    ((hAfter.symm ▸ hTailCard).trans (by decide : 5 ≤ 7)) hBig hmBig heBig (by decide +kernel)
      (abundance_eq_of_balance hP hBalance)

/-- With four sufficiently large seed blocks, all five primes after the
short prefix are too large to close its abundance gap. -/
theorem core45_far_four_huge_seed_blocks_impossible {n b : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 2 * 10 ^ 964 < a) (hBLarge : ∀ a ∈ B, 2 * 10 ^ 964 < a)
    (hLen : A.length + B.length = 4) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  dsimp only
  intro hCount
  exact core45_far_four_mixed_seed_blocks_impossible h hS hm4 he4 hb hCore hAbsent hAProd hBProd
    (fun a ha => (by decide +kernel : (10 : ℕ) ^ 751 ≤ 2 * 10 ^ 964).trans_lt (hALarge a ha))
    (fun a ha => (by decide +kernel : (10 : ℕ) ^ 806 ≤ 2 * 10 ^ 964).trans_lt (hBLarge a ha)) hLen hCount

/-- The binary square is impossible. An eleven square has base 191 or
193, giving an explicit bound for the binary valuation. -/
theorem core45_far_sixteen_eleven_square_cutoff {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let m := padicValNat 2 n
    let s := m / 2
    let t := n.factorization 11 / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      (s.Prime ∧ t.Prime) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p ∧ t = q ^ 2 ∧ (q = 191 ∨ q = 193) ∧ m ≤ 522886) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  change T.card ≤ 16 → _
  intro hCount
  have hSEq : 2 * s = m := by dsimp only [s, m]; omega
  have hTEq : 2 * t = e := by dsimp only [t, e]; omega
  have hmRel : m ≤ 7 * e + 1400 :=
    (core45_far_sixteen_relative_seed_bound h hS hm4 he4 hb hCore hAbsent hCount).2
  have hBinaryLow {p : ℕ} (hp : p.Prime) (hd : p ∣ s) : 2503 ≤ p :=
    core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hd
  have hCannot {p q j k : ℕ} (hp : p.Prime) (hq : q.Prime) (hqLo : 389 ≤ q)
      (hj : 0 < j) (hjSum : j + k = 3) (hSP : s = p ^ j) (hTQ : t = q ^ k) : False := by
    have hpLo := hBinaryLow hp (show p ∣ s by rw [hSP]; exact dvd_pow_self p hj.ne')
    have hpOdd := hp.odd_of_ne_two (by omega : p ≠ 2)
    have hqOdd := hq.odd_of_ne_two (by omega : q ≠ 2)
    have hInputA (a : ℕ) (ha : a ∈ List.replicate j p) : Odd a ∧ 2503 ≤ a := by
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
      exact ⟨hpOdd, hpLo⟩
    have hInputB (a : ℕ) (ha : a ∈ List.replicate k q) : Odd a ∧ 389 ≤ a := by
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
      exact ⟨hqOdd, hqLo⟩
    have hNonempty : List.replicate j p ≠ [] := by simp [List.replicate_eq_nil_iff, hj.ne']
    obtain ⟨A, hALen, hALarge, hASeed⟩ := binary_seed_quotient_chain_with_sophie_large hInputA hNonempty
    obtain ⟨B, hBLen, hBLarge, hBSeed⟩ := eleven_seed_quotient_chain_806 hInputB
    rw [List.prod_replicate, ← hSP, hSEq] at hASeed
    rw [List.prod_replicate, ← hTQ, hTEq] at hBSeed
    have hAProd : A.prod = (2 ^ m + 1) / 5 := by
      rw [hASeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
    have hBProd : B.prod = (1 + 11 ^ e) / 122 := by
      rw [hBSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
    simp only [List.length_replicate] at hALen hBLen
    exact core45_far_four_mixed_seed_blocks_impossible h hS hm4 he4 hb hCore hAbsent
      hAProd hBProd hALarge hBLarge (by omega) hCount
  obtain ⟨_, p, q, hp, hq, hCases⟩ := core45_far_sixteen_half_index_pairs h hS hm4 he4 hb hCore hAbsent hCount
  change (s = p ∧ t = q ∨ s = p ^ 2 ∧ t = q ∨ s = p ∧ t = q ^ 2) at hCases
  rcases hCases with ⟨hSP, hTQ⟩ | ⟨hSP, hTQ⟩ | ⟨hSP, hTQ⟩
  · have hsPrime : s.Prime := hSP.symm ▸ hp
    have htPrime : t.Prime := hTQ.symm ▸ hq
    exact Or.inl ⟨hsPrime, htPrime⟩
  · have hpLo := hBinaryLow hp (show p ∣ s by rw [hSP]; exact dvd_pow_self p (by decide : 2 ≠ 0))
    have hLo := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hpLo 2)
    rw [hSP] at hSEq
    rw [hTQ] at hTEq
    have hqLo : 389 ≤ q := by omega
    exact (hCannot hp hq hqLo (j := 2) (k := 1) (by decide) (by decide)
      hSP (by simpa only [pow_one] using hTQ)).elim
  · have hqHi : q < 389 := by
      by_contra! hBig
      exact hCannot hp hq hBig (j := 1) (k := 2) (by decide) (by decide)
        (by simpa only [pow_one] using hSP) hTQ
    have hqDvd : q ∣ t := by rw [hTQ]; exact dvd_pow_self q (by decide : 2 ≠ 0)
    have h13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
    have hPerfect : Erdos1052ElevenExponentExclusions.ProductPerfect n := ⟨prod_eq_two_mul h, h.2⟩
    have hqLo := Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
      hPerfect hS he4 hm4 h13 hq hqDvd
    have hqCases := prime_between_191_and_419 ⟨q, by omega⟩ hq hqLo
    change q = 191 ∨ q = 193 ∨ q ∈ Erdos1052ElevenResidueData.extraExclusions at hqCases
    rw [← or_assoc] at hqCases
    have hqSmall : q = 191 ∨ q = 193 := hqCases.resolve_right fun hEx =>
      Erdos1052ElevenExponentExclusions.excluded_additional_half_exponent_divisors
        hPerfect hS he4 hm4 h13 q hEx hqDvd
    have heUp := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : q ≤ 193) 2)
    have hBound : m ≤ 522886 := by omega
    exact Or.inr ⟨p, q, hp, hq, hSP, hTQ, hqSmall, hBound⟩

/-- If either half-exponent is a square, the binary valuation is explicitly
bounded in both far 45-prime cores at sixteen exterior primes. -/
theorem core45_far_sixteen_square_half_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let m := padicValNat 2 n
    let s := m / 2
    let t := n.factorization 11 / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      (s.Prime ∧ t.Prime) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p ^ 2 ∧ t = q ∧ p < 3207 ∧ m < 20569698) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p ∧ t = q ^ 2 ∧ (p < 3207 ∨ q < 465) ∧ m ≤ 3015544) := by
  dsimp only
  intro hCount
  rcases core45_far_sixteen_eleven_square_cutoff h hS hm4 he4 hb hCore hAbsent hCount with
    hPrime | ⟨p, q, hp, hq, hSP, hTQ, hqSmall, hm⟩
  · exact Or.inl hPrime
  · exact Or.inr (Or.inr ⟨p, q, hp, hq, hSP, hTQ, Or.inr (by omega), by omega⟩)

end OMA.Erdos1052Z11FarSixteenSquareHalfBounds
