import Erdos1052Z11FarSixteenRelativeSeedBound
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11FiveBlocksLargeFactors
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFourHugeExteriors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSixteenRelativeSeedBound (core45_far_sixteen_relative_seed_bound)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11FiveBlocksLargeFactors (seed_blocks_force_large_factors)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private binary_weight_le_of_bound lower_of_two_pow_dvd two_pow_dvd_of_binary_weight
  from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 51000

/-- A large binary valuation forces four exterior primes beyond the huge-prime cutoff. -/
theorem core45_far_four_huge_exteriors {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (hmHi : 106764 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → U ⊆ T → U.card = 9 →
      (∀ p ∈ U, p < 180000000000000000000000000000) →
    ∃ H ⊆ T \ U, H.card = 4 ∧ ∀ p ∈ H, 10 ^ 3696 ≤ p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  change T.card ≤ 16 → U ⊆ T → _
  intro hCount hU hUCard hUSmall
  change 106764 ≤ m at hmHi
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hmRel : m ≤ 7 * e + 1400 :=
    (core45_far_sixteen_relative_seed_bound h hS hm4 he4 hb hCore hAbsent hCount).2
  have heLo : 15052 ≤ e := by omega
  have heEven : e % 2 = 0 := by omega
  have hmSplit : 2 * s = m := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsBig : 50170 ≤ s - 1 := by dsimp only [s]; omega
  have hTail : (T \ U).card ≤ 7 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 9
  have hUWeight : (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 873 := calc
    _ ≤ ∑ _p ∈ U, (97 : ℕ) := Finset.sum_le_sum fun p hp =>
      binary_weight_le_of_bound (hUSmall p hp) (by decide +kernel)
    _ = 873 := by simp [hUCard]
  obtain ⟨r, hr, hrWeight, hrNoBinary, hrNoEleven, _⟩ :=
    nonseed_after_prefix_of_budget (k := 7) (L := 14784) hP E hm4 he4 hb hCP
      hU hTail hUWeight
      ((by decide : 379 + 873 + 7 * 14784 < 106764).trans_le hmHi) (by decide)
  change r ∈ T \ U at hr
  let K : ℕ := 10 ^ 3696
  let M : ℕ := 10 ^ 15048
  have hK : 1 < K := by
    simpa only [K, pow_zero] using
      Nat.pow_lt_pow_right (by decide : 1 < (10 : ℕ)) (by decide : 0 < (3696 : ℕ))
  have hKPow : K + 1 < (2 : ℕ) ^ 14785 := calc
    _ < K + K := Nat.add_lt_add_left hK K
    _ = K * 2 := (Nat.mul_two K).symm
    _ ≤ (2 ^ 4) ^ 3696 * 2 := by
      dsimp only [K]
      exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (by decide : (10 : ℕ) ≤ 2 ^ 4) 3696)
    _ = _ := by rw [← pow_mul, ← pow_succ]
  have hrBig : K < r := lower_of_two_pow_dvd hKPow (two_pow_dvd_of_binary_weight hrWeight)
  have hMPos : 0 < M := Nat.pow_pos (by decide : 0 < (10 : ℕ))
  have hMBinary : 5 * M < (2 : ℕ) ^ (s - 1) := calc
    _ < 10 ^ 3 * M := Nat.mul_lt_mul_of_pos_right (by decide) hMPos
    _ = 10 ^ 15051 := by dsimp only [M]; rw [← pow_add]
    _ = (10 ^ 3) ^ 5017 := by rw [← pow_mul]
    _ ≤ (2 ^ 10) ^ 5017 := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ 50170 := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two hsBig
  obtain ⟨a, d, hAB, haLower, hdLower, _, _, _, _⟩ := normalized_sophie_binary_blocks hsOdd hsLo
  have haBig : M < a := Nat.lt_of_mul_lt_mul_left (hMBinary.trans_le haLower)
  have hdBig : M < d := Nat.lt_of_mul_lt_mul_left (hMBinary.trans_le hdLower)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec heEven).1
  let Y := (1 + 11 ^ e) / 122
  have hYMul : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYBig : M < Y := by
    apply Nat.lt_of_mul_lt_mul_left (a := 122)
    rw [hYMul]
    calc
      _ < 10 ^ 4 * M := Nat.mul_lt_mul_of_pos_right (by decide) hMPos
      _ = 10 ^ 15052 := by dsimp only [M]; rw [← pow_add]
      _ ≤ 11 ^ 15052 := Nat.pow_le_pow_left (by decide) _
      _ ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) heLo
      _ ≤ _ := Nat.le_add_left _ _
  obtain ⟨hrT, hrU⟩ := Finset.mem_sdiff.mp hr
  let S := T.erase r
  have hUS : U ⊆ S := Finset.subset_erase.mpr ⟨hU, hrU⟩
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hOut : (S \ U).card ≤ 6 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hUS
    have hErase : S.card + 1 = T.card := Finset.card_erase_add_one hrT
    omega
  let D := [a, d, Y]
  have hAB' : (2 ^ m + 1) / 5 = a * d := hmSplit ▸ hAB
  have hDProd : D.prod = ((2 ^ m + 1) / 5) * Y := by
    simp only [D, List.prod_cons, List.prod_nil, Nat.mul_one, hAB', Nat.mul_assoc]
  have hSDiv : D.prod ∣ ∏ p ∈ S, p := by
    rw [hDProd]
    have hrX : ¬ r ∣ (2 ^ m + 1) / 5 :=
      fun hd => hrNoBinary (hd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    have hrY : ¬ r ∣ Y :=
      fun hd => hrNoEleven (hd.trans (Nat.div_dvd_of_dvd h122))
    have hCoprime : (((2 ^ m + 1) / 5) * Y).Coprime r :=
      ((hPrime r hrT).coprime_iff_not_dvd.mpr (fun hd =>
        ((hPrime r hrT).dvd_mul.mp hd).elim hrX hrY)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p : ℕ => p) hrT]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hUBound : (∏ p ∈ U, p) * K ^ 4 ≤ M := calc
    _ ≤ 10 ^ 264 * K ^ 4 :=
      Nat.mul_le_mul_right _ (nine_short_primes_product_le hUCard hUSmall)
    _ = _ := by dsimp only [K, M]; rw [← pow_mul, ← pow_add]
  have hLarge (x : ℕ) (hx : x ∈ D) : (∏ p ∈ U, p) * K ^ 4 < x := by
    simp only [D, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hUBound.trans_lt haBig
    · exact hUBound.trans_lt hdBig
    · exact hUBound.trans_lt hYBig
  obtain ⟨H, hH, hHCard, hHBig⟩ := seed_blocks_force_large_factors (D := D) (K := K) (k := 3) (n := 6)
    hUS hSPrime hOut (show 3 ≤ 3 from le_rfl) hK.le hSDiv hLarge
  have hrH : r ∉ H := fun hrH => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hH hrH)).1).1 rfl
  have hHSub : H ⊆ T \ U := by
    intro p hp
    obtain ⟨hpS, hpU⟩ := Finset.mem_sdiff.mp (hH hp)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hpS, hpU⟩
  refine ⟨insert r H, Finset.insert_subset hr hHSub, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hrH, hHCard]
  · intro p hp
    exact (Finset.mem_insert.mp hp).elim (fun heq => heq ▸ hrBig.le)
      (fun hMem => (hHBig p hMem).le)

end OMA.Erdos1052Z11FarFourHugeExteriors
