import Erdos1052Z11FarSixteenHalfIndexCounts
import Erdos1052Z11BinarySeedTooSmall
import Erdos1052Z11SaturatedBlockOutsideFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenSaturatedSeeds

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
open OMA.Erdos1052Z11SeedBlockBudget (seed_block_budget seed_blocks_cover_of_saturation)
open OMA.Erdos1052Z11SaturatedBlockOutsideFactors (saturated_two_large_binary_factors)
open OMA.Erdos1052Z11FarSixteenHalfIndexCounts
  (HasCoprimeSplit core45_far_sixteen_seed_block_budget)
open OMA.Erdos1052Z11BinarySeedTooSmall (binary_seed_too_small eleven_quotient_succ_le_pow)
open OMA.Erdos1052Z11BinarySeedQuotientChain (binary_seed_quotient_chain)
open OMA.Erdos1052Z11CoprimeBinaryHalfFactors (core45_coprime_binary_half_blocks)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private two_pow_dvd_of_binary_weight lower_of_two_pow_dvd binary_weight_le_of_bound
  from Erdos1052Z11LargeNonseedAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 1300

/-- When six seed blocks occupy the six seed places, at least two binary
blocks force the remaining exterior prime to receive its source from the
eleven seed. -/
theorem core45_far_saturated_seed_blocks {n b : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 2 ^ 1259 * 10 ^ 264 < a) (hBLarge : ∀ u ∈ B, 10 ^ 264 < u)
    (hLength : A.length + B.length = 6) (hTwo : 2 ≤ A.length) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 16 → ∃ q ∈ T, ∃ r ∈ T, q ∣ (1 + 11 ^ e) / 122 ∧ r ∣ q + 1 ∧
      ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e ∧
      2 ^ (m - 1258) ∣ r + 1 ∧ m ≤ 1258 + 7 * (e / 2) := by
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
  obtain ⟨U, hU, hUCard, hSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  obtain ⟨r, hr, hWLo, hrNoX, hrNoY⟩ :=
    core45_large_nonseed_of_small_nine_prefix h hS hm4 he4 hb hCore hCount hU hUCard hSmall
  change r ∈ T \ U at hr
  obtain ⟨hrT, hrU⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := hP p (Finset.mem_sdiff.mp hp).1
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hT p hp).1
  have hDvd : X * Y ∣ ∏ p ∈ T, p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hProdDiv : A.prod * B.prod ∣ ∏ p ∈ T, p := by rwa [hAProd, hBProd]
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hd => hrNoX ((hAProd ▸ hd).trans hXDiv)
  have hrB : ¬ r ∣ B.prod := fun hd => hrNoY ((hBProd ▸ hd).trans hYDiv)
  have hUProd := nine_short_primes_product_le hUCard hSmall
  have hScale : (10 : ℕ) ^ 264 ≤ 2 ^ 1259 * 10 ^ 264 := by decide +kernel
  have hA (a : ℕ) (ha : a ∈ A) : (∏ p ∈ U, p) < a :=
    (hUProd.trans hScale).trans_lt (hALarge a ha)
  have hB (a : ℕ) (ha : a ∈ B) : (∏ p ∈ U, p) < a :=
    hUProd.trans_lt (hBLarge a ha)
  have hSlots := seed_block_budget hU hPrime hr hrA hrB hProdDiv hA hB
  change U.card + A.length + B.length + 1 ≤ T.card at hSlots
  have hExact : U.card + A.length + B.length + 1 = T.card := by omega
  have hSeed := seed_blocks_cover_of_saturation hU hPrime hr hrA hrB hProdDiv hA hB hExact.ge
  let S := T.erase r
  let R := S \ U
  have hUS : U ⊆ S := fun p hp =>
    Finset.mem_erase.mpr ⟨fun hEq => hrU (hEq ▸ hp), hU hp⟩
  have hRCard : R.card = A.length + B.length := by
    rw [show R = S \ U from rfl, Finset.card_sdiff_of_subset hUS,
      show S = T.erase r from rfl, Finset.card_erase_of_mem hrT]
    omega
  have hProductS : A.prod * B.prod ∣ ∏ p ∈ S, p := by
    have hCoprime : (A.prod * B.prod).Coprime r :=
      ((hPrime r hrT).coprime_iff_not_dvd.mpr (fun hDiv =>
        ((hPrime r hrT).dvd_mul.mp hDiv).elim hrA hrB)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p => p) hrT]
    exact hProdDiv
  have hRSubset : R ⊆ T := Finset.sdiff_subset.trans (Finset.erase_subset r T)
  have hSeedFact (p : ℕ) (hp : p ∈ R) : p ∣ X ∨ p ∣ Y := by
    have hDiv := hSeed p hp
    rw [hAProd, hBProd] at hDiv
    exact (hPrime p (hRSubset hp)).dvd_mul.mp hDiv
  have hSCard : (S \ U).card = (A ++ B).length := by
    rw [List.length_append]
    exact hRCard
  have hAppendDiv : (A ++ B).prod ∣ ∏ p ∈ S, p := by simpa only [List.prod_append] using hProductS
  have hAppendLarge (p : ℕ) (hp : p ∈ A ++ B) : (∏ p ∈ U, p) < p :=
    (List.mem_append.mp hp).elim (hA p) (hB p)
  obtain ⟨a, ha, d, hd, had, haX, hdX, haBig, hdBig⟩ :=
    saturated_two_large_binary_factors (A := A) (B := B) (L := 2 ^ 1259) hUS
      (fun p hp => hPrime p (Finset.mem_of_mem_erase hp)) hSCard hAppendDiv hAppendLarge
      (fun a ha => (Nat.mul_le_mul_left _ hUProd).trans_lt (hALarge a ha))
      hTwo
  have hwSeed (p : ℕ) (hp : p ∈ R) : w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hT p (hRSubset hp)
    rcases hSeedFact p hp with hpX | hpY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) (hpX.trans hXDiv)
    · have hpDiv : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hpY.trans hYDiv
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hpDiv
  have hSumR : (∑ p ∈ R, w p) = 6 := by
    calc
      (∑ p ∈ R, w p) = ∑ _p ∈ R, 1 := Finset.sum_congr rfl hwSeed
      _ = 6 := by simp [hRCard, hLength]
  have hSumU : (∑ p ∈ U, w p) ≤ 873 := by
    calc
      (∑ p ∈ U, w p) ≤ ∑ _p ∈ U, 97 :=
        Finset.sum_le_sum fun p hp =>
          binary_weight_le_of_bound (hSmall p hp) (by decide +kernel)
      _ = 873 := by simp [hUCard]
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCoreP
  rw [← Finset.sum_erase_add T w hrT] at hVal
  change m = (∑ p ∈ S, w p) + w r + 379 at hVal
  rw [← Finset.sum_sdiff hUS] at hVal
  change m = (∑ p ∈ R, w p) + (∑ p ∈ U, w p) + w r + 379 at hVal
  rw [hSumR] at hVal
  have hrWeight : m - 1258 ≤ w r := by omega
  have hrPow : 2 ^ (m - 1258) ∣ r + 1 := two_pow_dvd_of_binary_weight hrWeight
  have hrBig : (10 : ℕ) ^ 39 < r :=
    lower_of_two_pow_dvd (by decide +kernel) (two_pow_dvd_of_binary_weight hWLo)
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hrDiv : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [hBalance]
    exact (Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_sdiff.mp hrT).1).mul_left _
  have hrSuccessors := ((hPrime r hrT).dvd_mul.mp hrDiv).resolve_left
    (fun hDiv => ((hPrime r hrT).dvd_mul.mp hDiv).elim hrNoX hrNoY)
  obtain ⟨q, hqP, hqSource⟩ :=
    ((hPrime r hrT).prime.dvd_finsetProd_iff (fun p => p + 1)).mp hrSuccessors
  have hqTwice := two_mul_le (hPrime r hrT) (hT r hrT).2 (hP q hqP).1 (hP q hqP).2 hqSource
  have hqGt : r + 1 ≤ q := by have hrTwo := (hPrime r hrT).two_le; omega
  have hqBig : (10 : ℕ) ^ 39 < q := hrBig.trans_le (by omega)
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 39 := by
    decide +kernel
  have hqT : q ∈ T := Finset.mem_sdiff.mpr
    ⟨hqP, fun hMem => hqBig.not_ge (hCoreSmall b hb q hMem).le⟩
  have hLSmall : (180000000000000000000000000000 : ℕ) ≤ 10 ^ 39 := by decide
  have hqR : q ∈ R := Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by omega, hqT⟩, fun hqU =>
      (hSmall q hqU).not_ge (hLSmall.trans hqBig.le)⟩
  have hqPow : 2 ^ (m - 1258) ≤ q := (Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hqGt
  have hqNoBinary := binary_seed_too_small (g := 1258) (by omega : 1258 ≤ m) (by omega : 0 < m)
    (hPrime a (hRSubset ha)) (hPrime d (hRSubset hd)) had
    ((hAProd ▸ haX).trans hXDiv) ((hAProd ▸ hdX).trans hXDiv) haBig.le hdBig.le (hPrime q hqT) hqPow
  have hqY := (hSeedFact q hqR).resolve_left (fun hDiv => hqNoBinary (hDiv.trans hXDiv))
  have hYPos : 0 < Y := Nat.pos_of_dvd_of_pos hYDiv (by positivity)
  have hUpper := eleven_quotient_succ_le_pow (by omega : 0 < e) (by omega : e % 2 = 0)
  have hPower : (2 : ℕ) ^ (m - 1258) ≤ 2 ^ (7 * (e / 2)) :=
    hqPow.trans ((Nat.le_succ_of_le (Nat.le_of_dvd hYPos hqY)).trans hUpper)
  have hExp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hPower
  exact ⟨q, hqT, r, hrT, hqY, hqSource, hrNoX, hrNoY, hrPow, by omega⟩

/-- At either small eleven exponent the binary seed admits at most four
large blocks after the nine short primes and the nonseed source constraint. -/
theorem core45_far_small_eleven_binary_block_bound {n b : ℕ} {A : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hALarge : ∀ a ∈ A, 2 ^ 1259 * 10 ^ 264 < a) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → A.length ≤ 4 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let Y := (1 + 11 ^ n.factorization 11) / 122
  change (P \ coreWith2179742219647188991 b).card ≤ 16 → _
  intro hCount
  have hYLarge : (10 : ℕ) ^ 264 < Y := by
    dsimp only [Y]
    rcases he with he | he <;> rw [he] <;> decide +kernel
  have hBProd : ([Y] : List ℕ).prod = Y := by simp
  have hBLarge (u : ℕ) (hu : u ∈ [Y]) : 10 ^ 264 < u := by
    simpa only [List.mem_singleton.mp hu] using hYLarge
  have hScale : (10 : ℕ) ^ 264 ≤ 2 ^ 1259 * 10 ^ 264 := by decide +kernel
  have hCap := core45_far_sixteen_seed_block_budget h hS hm4 he4 hb hCore hAbsent
    hAProd hBProd (fun a ha => hScale.trans_lt (hALarge a ha)) hBLarge hCount
  simp only [List.length_singleton] at hCap
  by_contra! hMany
  have hAll : A.length + ([Y] : List ℕ).length = 6 := by
    rw [List.length_singleton]
    omega
  obtain ⟨_, _, _, _, _, _, _, _, _, hBound⟩ :=
    core45_far_saturated_seed_blocks h hS hm4 he4 hb hCore hAbsent
      hAProd hBProd hALarge hBLarge hAll (by omega) hCount
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  omega

/-- In the two short eleven-exponent cases the binary half-index has at most
four prime factors with multiplicity, or three when it has a coprime split. -/
theorem core45_far_small_eleven_binary_half_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      s.primeFactorsList.length ≤ 4 ∧ (HasCoprimeSplit s → s.primeFactorsList.length ≤ 3) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let m := padicValNat 2 n
  let s := m / 2
  change (P \ coreWith2179742219647188991 b).card ≤ 16 →
    s.primeFactorsList.length ≤ 4 ∧ (HasCoprimeSplit s → s.primeFactorsList.length ≤ 3)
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
  have hSize : (2 : ℕ) ^ 1259 * 10 ^ 264 < (10 ^ 107) ^ 14 := by decide +kernel
  obtain ⟨A, hLen, hLarge, hSeed⟩ := binary_seed_quotient_chain hIndex
  have hAProd : A.prod = (2 ^ m + 1) / 5 := by
    rw [Nat.prod_primeFactorsList hsNonzero, hsExp] at hSeed
    rw [hSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  constructor
  · rw [← hLen]
    exact core45_far_small_eleven_binary_block_bound h hS hm4 he4 hb hCore hAbsent he
      hAProd (fun a ha => hSize.trans (hLarge a ha)) hCount
  · rintro ⟨a, d, ha, hd, had, hProduct⟩
    obtain ⟨D, hDLen, hDLarge, hDProd⟩ :=
      core45_coprime_binary_half_blocks h hS hm4 he4 hb hCore ha hd had hProduct
    have hD := core45_far_small_eleven_binary_block_bound h hS hm4 he4 hb hCore hAbsent he
      hDProd (fun u hu => hSize.trans (hDLarge u hu)) hCount
    change D.length = s.primeFactorsList.length + 1 at hDLen
    omega

end OMA.Erdos1052Z11FarSixteenSaturatedSeeds
