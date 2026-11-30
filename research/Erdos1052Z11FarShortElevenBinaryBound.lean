import Erdos1052Z11FarShortElevenEleventhExterior
import Erdos1052Z11FarFourteenAbundanceClosure
import Erdos1052Z11TwoNonseedSeedPartition
import Erdos1052Z11FarSquareNonseedWeights
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenBinaryBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarShortElevenFiveLarge (core45_far_short_eleven_five_large)
open OMA.Erdos1052Z11FarShortElevenEleventhExterior (core45_far_short_eleven_prefix_bounds)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11TwoNonseedSeedPartition (saturated_two_binary_two_nonseed_partition)
open OMA.Erdos1052Z11FarSquareNonseedWeights
  (core45_short_eleven_nonseed_weights_of_m_ge_10000 large_of_weight_above_3600)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_folding_eleven)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_product_bound from Erdos1052Z11FarFourteenAbundanceClosure
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 5200

/-- Both far sixteen-exterior profiles with eleven exponent 382 or 386
have binary valuation strictly below 10000. -/
theorem core45_far_short_eleven_binary_lt_10000 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n < 10000 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → m < 10000
  intro hCount
  by_contra! hmLo
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨U, hU, hUCard, hUSmall, hUSum, hUProd⟩ :=
    (core45_far_short_eleven_prefix_bounds h hS hm4 he4 hb hCore hAbsent heShort hCount).2
  obtain ⟨H, hH, _, hHBig, N, hNH, hNCard, hNNoSeed⟩ :=
    core45_far_short_eleven_five_large h hS hm4 he4 hb hCore hAbsent heShort hCount
  have hN : N ⊆ T \ U := by
    intro r hr
    exact Finset.mem_sdiff.mpr ⟨hH (hNH hr), fun hrU =>
      (hUSmall r hrU).not_ge
        ((by decide : 5 * 10 ^ 59 ≤ 4 * 10 ^ 60).trans (hHBig r (hNH hr)).le)⟩
  obtain ⟨A, B, hAB, hALo, hBLo, _, _⟩ := binary_quotient_two_factor_bounds
    hm4 (show 6 ≤ m by omega)
  change X = A * B at hAB
  let S : List ℕ := [A, B]
  have hSCard : S.length = 2 := rfl
  have hSProd : S.prod = X := by
    simpa only [S, List.prod_cons, List.prod_nil, Nat.mul_one] using hAB.symm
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
    ⟨fun hDiv => (hNNoSeed r hr).1 (hDiv.trans hXDiv),
      fun hDiv => (hNNoSeed r hr).2 (hDiv.trans hYDiv)⟩
  have hFloor : 5 * (10 ^ 1080 * (∏ p ∈ U, p)) < (2 : ℕ) ^ (2 * (m / 4)) := by
    calc
      _ ≤ 5 * (10 ^ 1080 * 10 ^ 304) :=
        Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hUProd)
      _ < 2 ^ 5000 := by decide +kernel
      _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hSLarge (a : ℕ) (ha : a ∈ S) : 10 ^ 1080 * (∏ p ∈ U, p) < a := by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Nat.lt_of_mul_lt_mul_left (hFloor.trans_le hALo)
    · exact Nat.lt_of_mul_lt_mul_left (hFloor.trans_le hBLo)
  have hYL : (∏ p ∈ U, p) < Y := by
    have hY : (10 : ℕ) ^ 304 < Y := by
      change e = 382 ∨ e = 386 at heShort
      dsimp only [Y]
      rcases heShort with he | he <;> rw [he] <;> decide +kernel
    exact hUProd.trans_lt hY
  obtain ⟨K, q, hK, hKCard, hq, hqK, hqY, hKInfo, hCover⟩ :=
    saturated_two_binary_two_nonseed_partition (L := 10 ^ 1080) hPrime hU hUCard hN hNCard
      hCount hSProd hSCard hCoprime hSeeds hNNo (by decide +kernel) hSLarge hYL
  have hRest (p : ℕ) (hp : p ∈ (T \ U) \ N) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
    have hpTail := (Finset.mem_sdiff.mp hp).1
    rw [hCover] at hpTail
    rcases Finset.mem_insert.mp hpTail with rfl | hpTail
    · exact Or.inr (hqY.trans hYDiv)
    · rcases Finset.mem_union.mp hpTail with hpK | hpN
      · exact Or.inl ((hKInfo p hpK).1.trans hXDiv)
      · exact ((Finset.mem_sdiff.mp hp).2 hpN).elim
  have hNLarge (r : ℕ) (hr : r ∈ N) : (10 : ℕ) ^ 1080 ≤ r :=
    (large_of_weight_above_3600
      (core45_short_eleven_nonseed_weights_of_m_ge_10000 h hS hm4 he4 hb hCore heShort hmLo
        hCount hU hUCard hUSmall hUSum hN hNCard hNNoSeed hRest r hr)).le
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hqTail : q ∈ P \ D := by
    rw [hAfter]
    obtain ⟨hqT, hqUN⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_sdiff.mpr ⟨hqT, fun hqU => hqUN (Finset.mem_union_left N hqU)⟩
  have hqOut : q ∉ K ∪ N := by
    intro hMem
    exact (Finset.mem_union.mp hMem).elim hqK (fun hqN =>
      (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_right U hqN))
  have hTail : P \ insert q D = K ∪ N := by
    have hErase : P \ insert q D = (P \ D).erase q := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
      tauto
    rw [hErase, hAfter, hCover, Finset.erase_insert hqOut]
  have hFour : (P \ insert q D).card ≤ 4 := by
    rw [hTail]
    exact (Finset.card_union_le K N).trans (by rw [hKCard, hNCard])
  have hLarge (p : ℕ) (hp : p ∈ P \ insert q D) : 10 ^ 1080 ≤ p := by
    rw [hTail] at hp
    exact (Finset.mem_union.mp hp).elim (fun hpK => (hKInfo p hpK).2.le) (hNLarge p)
  have hCU : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, p) ≤ 10 ^ 657 := by
    rw [show D = C ∪ U from rfl, Finset.prod_union hCU,
      show (10 : ℕ) ^ 657 = 10 ^ 353 * 10 ^ 304 from pow_add 10 353 304]
    exact Nat.mul_le_mul (core_product_bound hb) hUProd
  have heBound : 11 ^ e ≤ (10 : ℕ) ^ 402 := by
    change e = 382 ∨ e = 386 at heShort
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  have hDenSeed : (∏ p ∈ D, p) * 11 ^ e ≤ 10 ^ 1059 := by
    calc
      _ ≤ 10 ^ 657 * 10 ^ 402 := Nat.mul_le_mul hDen heBound
      _ = _ := (pow_add _ 657 402).symm
  have hmLarge : (10 : ℕ) ^ 1080 ≤ 2 ^ m :=
    (by decide +kernel : (10 : ℕ) ^ 1080 ≤ 2 ^ 3600).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  exact no_abundance_balance_of_large_tail_folding_eleven (fun p hp => (hP p hp).1.pos)
    hDP hqTail (hqY.trans hYDiv) hDenSeed hFour hLarge hmLarge (by decide +kernel)
    (abundance_eq_of_balance hP hBalance)

end OMA.Erdos1052Z11FarShortElevenBinaryBound
