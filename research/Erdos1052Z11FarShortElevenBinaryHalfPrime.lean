import Erdos1052Z11FarSquareEleventhExterior
import Erdos1052Z11FarSixteenBinaryPrimeOrSquare
import Erdos1052Z11FarFourteenAbundanceClosure
import Erdos1052Z11TwoNonseedSeedPartition
import Erdos1052Z11FarSquareNonseedWeights
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenBinaryHalfPrime

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSquareEleventhExterior (core45_far_square_eleventh_bound)
open OMA.Erdos1052Z11FarSixteenBinaryPrimeOrSquare (core45_far_small_eleven_binary_prime_or_square)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11FarSquareTwoLargeNonseed (core45_square_two_large_nonseed_at_cut)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11BinarySeedQuotientChain (binary_seed_quotient_chain)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11TwoNonseedSeedPartition (saturated_two_binary_two_nonseed_partition)
open OMA.Erdos1052Z11FarSquareNonseedWeights (core45_square_nonseed_weights)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_folding_eleven)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_product_bound from Erdos1052Z11FarFourteenAbundanceClosure
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private two_pow_dvd_of_binary_weight lower_of_two_pow_dvd from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 3800

/-- The prime-square binary half-index is impossible in the far
sixteen-exterior profiles with the eleven exponent 382 or 386. -/
theorem core45_far_square_short_eleven_impossible {n b a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (ha : a.Prime) (haLo : 2503 ≤ a) (hSquare : padicValNat 2 n / 2 = a ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → False
  intro hCount
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨U, hU, hUCard, hUSmall, hUSum, hUProd⟩ :=
    core45_far_square_eleventh_bound h hS hm4 he4 hb hCore hAbsent heSmall ha haLo hSquare hCount
  obtain ⟨V, hV, hVCard, hVSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  have hVBound : ∀ p ∈ V, p < 10 ^ 39 := fun p hp =>
    (hVSmall p hp).trans_le (by decide)
  obtain ⟨N, hNV, hNCard, hNInfo⟩ := core45_square_two_large_nonseed_at_cut
    (L := 4 * 10 ^ 60) h hS hm4 he4 hb hCore heSmall ha haLo hSquare
    (by decide +kernel) (by decide +kernel) hCount hV hVCard hVBound
  have hN : N ⊆ T \ U := by
    intro r hr
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hNV hr)).1,
      fun hrU => (hUSmall r hrU).not_ge ((by decide : (5 * 10 ^ 59 : ℕ) ≤ 4 * 10 ^ 60).trans
        (hNInfo r hr).1.le)⟩
  have hSq : m / 2 = a ^ 2 := hSquare
  have hm : m = 2 * (a ^ 2) := by rw [← hSq]; omega
  have hmLower : 12530018 ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left haLo 2)
  have haOdd : Odd a := ha.odd_of_ne_two (by omega)
  have hFactors (p : ℕ) (hp : p ∈ ([a, a] : List ℕ)) : Odd p ∧ 2503 ≤ p := by
    have hpEq : p = a := by simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using hp
    rw [hpEq]
    exact ⟨haOdd, haLo⟩
  obtain ⟨A, hALen, hALarge, hASeed⟩ := binary_seed_quotient_chain hFactors
  have hACard : A.length = 2 := hALen
  have hAProd : A.prod = X := by
    rw [show ([a, a] : List ℕ).prod = a ^ 2 by simp [pow_two]] at hASeed
    change A.prod = (2 ^ m + 1) / 5
    rw [hm, hASeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  obtain ⟨hSeeds, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hSeeds
  change X.Coprime Y at hCoprime
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hNNo (r : ℕ) (hr : r ∈ N) : ¬ r ∣ X ∧ ¬ r ∣ Y :=
    ⟨fun hDiv => (hNInfo r hr).2.1 (hDiv.trans hXDiv),
      fun hDiv => (hNInfo r hr).2.2 (hDiv.trans hYDiv)⟩
  have hAL (p : ℕ) (hp : p ∈ A) : 10 ^ 1080 * (∏ p ∈ U, p) < p :=
    ((Nat.mul_le_mul_left _ hUProd).trans (by decide +kernel)).trans_lt (hALarge p hp)
  have hYL : (∏ p ∈ U, p) < Y := by
    have hY : (10 : ℕ) ^ 304 < Y := by
      change e = 382 ∨ e = 386 at heSmall
      dsimp only [Y]
      rcases heSmall with he | he <;> rw [he] <;> decide +kernel
    exact hUProd.trans_lt hY
  obtain ⟨B, q, hB, hBCard, hq, hqB, hqY, hBInfo, hCover⟩ :=
    saturated_two_binary_two_nonseed_partition (L := 10 ^ 1080) hPrime hU hUCard hN hNCard
      hCount hAProd hACard hCoprime hSeeds hNNo (by decide +kernel) hAL hYL
  have hRaw (p : ℕ) (hp : p ∈ (T \ U) \ N) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
    have hpTail := (Finset.mem_sdiff.mp hp).1
    rw [hCover] at hpTail
    rcases Finset.mem_insert.mp hpTail with rfl | hpTail
    · exact Or.inr (hqY.trans hYDiv)
    · rcases Finset.mem_union.mp hpTail with hpB | hpN
      · exact Or.inl ((hBInfo p hpB).1.trans hXDiv)
      · exact ((Finset.mem_sdiff.mp hp).2 hpN).elim
  have hNWeight (r : ℕ) (hr : r ∈ N) : 3600 < padicValNat 2 (r + 1) :=
    core45_square_nonseed_weights h hS hm4 he4 hb hCore heSmall ha haLo hSquare
      hCount hU hUCard hUSmall hUSum hN hNCard (fun p hp => (hNInfo p hp).2) hRaw r hr
  have hNLarge (r : ℕ) (hr : r ∈ N) : (10 : ℕ) ^ 1080 ≤ r := by
    have hPow : 2 ^ 3600 ∣ r + 1 := two_pow_dvd_of_binary_weight (hNWeight r hr).le
    exact (lower_of_two_pow_dvd (by decide +kernel) hPow).le
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hqTail : q ∈ P \ D := by
    rw [hAfter]
    obtain ⟨hqT, hqUN⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_sdiff.mpr ⟨hqT, fun hqU => hqUN (Finset.mem_union_left N hqU)⟩
  have hqOut : q ∉ B ∪ N := by
    intro hMem
    exact (Finset.mem_union.mp hMem).elim hqB (fun hqN =>
      (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_right U hqN))
  have hTail : P \ insert q D = B ∪ N := by
    have hErase : P \ insert q D = (P \ D).erase q := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
      tauto
    rw [hErase, hAfter, hCover, Finset.erase_insert hqOut]
  have hFour : (P \ insert q D).card ≤ 4 := by
    rw [hTail]
    exact (Finset.card_union_le B N).trans (by rw [hBCard, hNCard])
  have hLarge (p : ℕ) (hp : p ∈ P \ insert q D) : 10 ^ 1080 ≤ p := by
    rw [hTail] at hp
    exact (Finset.mem_union.mp hp).elim (fun hpB => (hBInfo p hpB).2.le) (hNLarge p)
  have hCU : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, p) ≤ 10 ^ 657 := by
    rw [show D = C ∪ U from rfl, Finset.prod_union hCU,
      show (10 : ℕ) ^ 657 = 10 ^ 353 * 10 ^ 304 from pow_add 10 353 304]
    exact Nat.mul_le_mul (core_product_bound hb) hUProd
  have heBound : 11 ^ e ≤ (10 : ℕ) ^ 402 := by
    change e = 382 ∨ e = 386 at heSmall
    rcases heSmall with he | he <;> rw [he] <;> decide +kernel
  have hDenSeed : (∏ p ∈ D, p) * 11 ^ e ≤ 10 ^ 1059 := by
    calc
      _ ≤ 10 ^ 657 * 10 ^ 402 := Nat.mul_le_mul hDen heBound
      _ = _ := (pow_add _ 657 402).symm
  have hMLarge : (10 : ℕ) ^ 1080 ≤ 2 ^ m :=
    (by decide +kernel : (10 : ℕ) ^ 1080 ≤ 2 ^ 3600).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  exact no_abundance_balance_of_large_tail_folding_eleven (fun p hp => (hP p hp).1.pos)
    hDP hqTail (hqY.trans hYDiv) hDenSeed hFour hLarge hMLarge (by decide +kernel)
    (abundance_eq_of_balance hP hBalance)

/-- In either far sixteen-exterior profile with short eleven exponent,
the binary half-index is prime. -/
theorem core45_far_short_eleven_binary_half_prime {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heSmall : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → (padicValNat 2 n / 2).Prime := by
  dsimp only
  intro hCount
  rcases core45_far_small_eleven_binary_prime_or_square h hS hm4 he4 hb hCore hAbsent heSmall hCount with
    hPrime | ⟨a, ha, haLo, hSquare⟩
  · exact hPrime
  · exact (core45_far_square_short_eleven_impossible h hS hm4 he4 hb hCore
      hAbsent heSmall ha haLo hSquare hCount).elim

end OMA.Erdos1052Z11FarShortElevenBinaryHalfPrime
