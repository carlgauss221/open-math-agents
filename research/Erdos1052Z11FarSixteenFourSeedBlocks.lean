import Erdos1052Z11FarSixteenFiveBinaryBlocks
import Erdos1052Z11FarNoSixLargeExteriors
import Erdos1052Z11FiveBlocksLargeFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenFourSeedBlocks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (core45_large_nonseed_of_small_nine_prefix)
open OMA.Erdos1052Z11FiveBlocksLargeFactors (five_seed_blocks_force_five_large)
open OMA.Erdos1052Z11FarNoSixLargeExteriors (core45_far_no_six_large_exteriors)
open OMA.Erdos1052Z11SophieBinarySeedQuotientChain (binary_seed_quotient_chain_with_sophie_large)
open OMA.Erdos1052Z11SophieCoprimeBinaryHalfFactors (core45_coprime_binary_half_blocks_with_sophie_large)
open OMA.Erdos1052Z11ElevenSeedQuotientChain (eleven_seed_quotient_chain_large)
open OMA.Erdos1052Z11CoprimeElevenSeedBlockList (coprime_eleven_seed_block_list_large)
open OMA.Erdos1052Z11FarSixteenHalfIndexCounts (HasCoprimeSplit)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private half_index_count_ge_two_of_split from Erdos1052Z11FarSixteenSophieBlockCount
open private prime_power_of_no_coprime_split from Erdos1052Z11CoprimeBinaryHalfFactors

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1000

/-- Five large seed blocks together with a nonseed would give six large
exteriors, contradicting the certified eleventh-exterior cutoff. -/
theorem core45_far_sixteen_seed_blocks_le_four {n b : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 10 ^ 394 < a) (hBLarge : ∀ a ∈ B, 10 ^ 394 < a) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → A.length + B.length ≤ 4 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let e := n.factorization 11
  let K : ℕ := 4 * 10 ^ 60
  change T.card ≤ 16 → _
  intro hCount
  by_contra! hLen
  obtain ⟨U, hU, hUCard, hUSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  obtain ⟨r, hr, hrWeight, hrNoBinary, hrNoEleven⟩ :=
    core45_large_nonseed_of_small_nine_prefix h hS hm4 he4 hb hCore hCount hU hUCard hUSmall
  change U ⊆ T at hU
  change r ∈ T \ U at hr
  have hrBig : K < r := lower_of_two_pow_dvd
    (by decide +kernel : K + 1 < (2 : ℕ) ^ 537) (two_pow_dvd_of_binary_weight hrWeight)
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  obtain ⟨hrT, hrU⟩ := Finset.mem_sdiff.mp hr
  let S := T.erase r
  have hUS : U ⊆ S := Finset.subset_erase.mpr ⟨hU, hrU⟩
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hOut : (S \ U).card ≤ 6 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hUS
    have hErase : S.card + 1 = T.card := Finset.card_erase_add_one hrT
    omega
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hd =>
    hrNoBinary ((hAProd ▸ hd).trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hrB : ¬ r ∣ B.prod := fun hd =>
    hrNoEleven ((hBProd ▸ hd).trans (Nat.div_dvd_of_dvd h122))
  have hSDiv : (A ++ B).prod ∣ ∏ p ∈ S, p := by
    rw [List.prod_append]
    have hCoprime : (A.prod * B.prod).Coprime r :=
      ((hPrime r hrT).coprime_iff_not_dvd.mpr (fun hd =>
        ((hPrime r hrT).dvd_mul.mp hd).elim hrA hrB)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p : ℕ => p) hrT,
      hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hProduct : (∏ p ∈ U, p) * K ^ 2 ≤ 10 ^ 394 :=
    (Nat.mul_le_mul_right _ (nine_short_primes_product_le hUCard hUSmall)).trans (by decide +kernel)
  have hLarge (p : ℕ) (hp : p ∈ A ++ B) : (∏ q ∈ U, q) * K ^ 2 < p :=
    hProduct.trans_lt ((List.mem_append.mp hp).elim (hALarge p) (hBLarge p))
  obtain ⟨H, hH, hHCard, hHBig⟩ := five_seed_blocks_force_five_large hUS hSPrime hOut
    (by rw [List.length_append]; omega) (by decide : 1 ≤ K) hSDiv hLarge
  have hrH : r ∉ H := fun hrH => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hH hrH)).1).1 rfl
  have hHSub : H ⊆ T := fun p hp => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hH hp)).1
  exact core45_far_no_six_large_exteriors h hS hm4 he4 hb hCore hAbsent hCount
    (Finset.insert_subset hrT hHSub) (by simp [Finset.card_insert_of_notMem hrH, hHCard])
    (fun p hp => (Finset.mem_insert.mp hp).elim (fun heq => heq ▸ hrBig.le)
      (fun hMem => (hHBig p hMem).le))

/-- Neither half-exponent splits coprimely. Their joint multiplicity is at
most three, so at most one half-exponent is the square of a prime. -/
theorem core45_far_sixteen_half_index_pairs {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      s.primeFactorsList.length + t.primeFactorsList.length ≤ 3 ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
          (s = p ∧ t = q ∨ s = p ^ 2 ∧ t = q ∨ s = p ∧ t = q ^ 2) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → _
  intro hCount
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hs : 1 < s := by dsimp only [s]; omega
  have ht : 1 < t := by dsimp only [t]; omega
  have hsExp : 2 * s = m := by dsimp only [s, m]; omega
  have htExp : 2 * t = e := by dsimp only [t, e]; omega
  have hsLen := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil s).mpr hs)
  have htLen := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil t).mpr ht)
  have hBinaryFacts (p : ℕ) (hp : p ∈ s.primeFactorsList) : Odd p ∧ 2503 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLow := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hPrime
      (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLow⟩
  have hElevenLow (p : ℕ) (hp : p.Prime) (hd : p ∣ t) : 191 ≤ p :=
    Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
      ⟨prod_eq_two_mul h, h.2⟩ hS he4 hm4 (core45_thirteen_not_dvd h hS hm4 he4 hb hCore) hp hd
  have hElevenFacts (p : ℕ) (hp : p ∈ t.primeFactorsList) : Odd p ∧ 191 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLow := hElevenLow p hPrime (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLow⟩
  obtain ⟨A, hALen, hALarge, hASeed⟩ :=
    binary_seed_quotient_chain_with_sophie_large hBinaryFacts ((Nat.primeFactorsList_ne_nil s).mpr hs)
  obtain ⟨B, hBLen, hBLarge, hBSeed⟩ := eleven_seed_quotient_chain_large hElevenFacts
  have hAProd : A.prod = X := by
    rw [Nat.prod_primeFactorsList (by omega : s ≠ 0), hsExp] at hASeed
    change A.prod = (2 ^ m + 1) / 5
    rw [hASeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  have hBProd : B.prod = Y := by
    rw [Nat.prod_primeFactorsList (by omega : t ≠ 0), htExp] at hBSeed
    change B.prod = (1 + 11 ^ e) / 122
    rw [hBSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  have hBudget {D E : List ℕ} (hD : D.prod = X) (hE : E.prod = Y)
      (hDL : ∀ d ∈ D, 10 ^ 394 < d) (hEL : ∀ a ∈ E, 10 ^ 394 < a) : D.length + E.length ≤ 4 :=
    core45_far_sixteen_seed_blocks_le_four h hS hm4 he4 hb hCore hAbsent hD hE hDL hEL hCount
  have hSmall (a : ℕ) (ha : a ∈ A) : 10 ^ 394 < a :=
    (by decide +kernel : (10 : ℕ) ^ 394 ≤ 10 ^ 751).trans_lt (hALarge a ha)
  have hSize := hBudget hAProd hBProd hSmall hBLarge
  have hK : s.primeFactorsList.length + t.primeFactorsList.length ≤ 3 := by omega
  have hNoBin : ¬ HasCoprimeSplit s := by
    intro hSplit
    have hTwo := half_index_count_ge_two_of_split hSplit
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    obtain ⟨D, hDLen, hDLarge, hDProd⟩ :=
      core45_coprime_binary_half_blocks_with_sophie_large h hS hm4 he4 hb hCore ha hd had hMul
    change D.length = s.primeFactorsList.length + 3 at hDLen
    have hBound := hBudget hDProd hBProd
      (fun v hv => (by decide +kernel : (10 : ℕ) ^ 394 ≤ 10 ^ 751).trans_lt (hDLarge v hv)) hBLarge
    omega
  have hNoEleven : ¬ HasCoprimeSplit t := by
    intro hSplit
    have hTwo := half_index_count_ge_two_of_split hSplit
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    have hYDiv : Y ∣ ∏ p ∈ T, p :=
      (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
    have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
      (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
    have hNo2 : ¬ 2 ∣ Y := fun hDiv =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp
        (mem_of_prime_dvd_prime_product hPrime Nat.prime_two (hDiv.trans hYDiv))).1).1).1 rfl
    have hNo61 : ¬ 61 ∣ Y := by
      intro hDiv
      have hMem := mem_of_prime_dvd_prime_product hPrime (by decide : Nat.Prime 61) (hDiv.trans hYDiv)
      have h61C : ∀ b ∈ partners, 61 ∈ coreWith2179742219647188991 b := by decide +kernel
      exact (Finset.mem_sdiff.mp hMem).2 (h61C b hb)
    obtain ⟨E, hELen, hELarge, hEProd⟩ :=
      coprime_eleven_seed_block_list_large he4 ha hd had hMul hElevenLow hNo2 hNo61
    have hFactors := (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) (by omega : d ≠ 0)).length_eq
    rw [hMul, List.length_append] at hFactors
    have hBound := hBudget hAProd hEProd.symm hSmall hELarge
    omega
  obtain ⟨p, hp, hP⟩ := prime_power_of_no_coprime_split hs hNoBin
  obtain ⟨q, hq, hQ⟩ := prime_power_of_no_coprime_split ht hNoEleven
  refine ⟨hK, p, q, hp, hq, ?_⟩
  have hLengths : (s.primeFactorsList.length = 1 ∧ t.primeFactorsList.length = 1) ∨
      (s.primeFactorsList.length = 2 ∧ t.primeFactorsList.length = 1) ∨
      (s.primeFactorsList.length = 1 ∧ t.primeFactorsList.length = 2) := by omega
  rcases hLengths with ⟨hSOne, hTOne⟩ | ⟨hSTwo, hTOne⟩ | ⟨hSOne, hTTwo⟩
  · exact Or.inl ⟨by simpa only [hSOne, pow_one] using hP, by simpa only [hTOne, pow_one] using hQ⟩
  · exact Or.inr (Or.inl ⟨by simpa only [hSTwo] using hP, by simpa only [hTOne, pow_one] using hQ⟩)
  · exact Or.inr (Or.inr ⟨by simpa only [hSOne, pow_one] using hP, by simpa only [hTTwo] using hQ⟩)

end OMA.Erdos1052Z11FarSixteenFourSeedBlocks
