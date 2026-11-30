import Erdos1052Z11FarShortElevenEleventhExterior
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11SophieSupplierObstruction
import Erdos1052Z11TwoNonseedChainSizes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarShortElevenFiveLarge (core45_far_short_eleven_five_large_with_partition)
open OMA.Erdos1052Z11FarShortElevenEleventhExterior (core45_far_short_eleven_prefix_bounds)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open OMA.Erdos1052Z11SophieSupplierObstruction (no_sophie_factor_supplier)
open OMA.Erdos1052Z11TwoNonseedChainSizes (two_nonseed_chain_exceeds_seeds)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 2000

/-- A sufficiently small eleven seed and the stated partition of at most
sixteen exteriors are incompatible with the two nonseed suppliers. -/
theorem core45_far_impossible_of_eleven_lt_binary_relative {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hRel : 1 + 11 ^ n.factorization 11 < 2 ^ (padicValNat 2 n / 2 - 700))
    (hCount : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 16)
    (hU11 : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      let T := P \ coreWith2179742219647188991 b
      ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
        (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304)
    (hH5 : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      let T := P \ coreWith2179742219647188991 b
      let m := padicValNat 2 n
      let e := n.factorization 11
      ∃ H ⊆ T, H.card = 5 ∧ (∀ p ∈ H, 4 * 10 ^ 60 < p) ∧
        ∃ N ⊆ H, N.card = 2 ∧ (∀ r ∈ N, ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e) ∧
          ∀ p ∈ H \ N, p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) : False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 16 at hCount
  change 1 + 11 ^ e < 2 ^ (m / 2 - 700) at hRel
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨U, hU, hUCard, hUSmall, hUSum, _⟩ := hU11
  obtain ⟨H, hH, hHCard, hHBig, N, hNH, hNCard, hNFree, hRole⟩ := hH5
  let V := T \ U
  have hHV : H ⊆ V := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hH hp, fun hpU =>
      (hUSmall p hpU).not_ge ((by decide : 5 * 10 ^ 59 ≤ 4 * 10 ^ 60).trans (hHBig p hp).le)⟩
  have hVCard : V.card ≤ 5 := calc
    _ = T.card - U.card := Finset.card_sdiff_of_subset hU
    _ = T.card - 11 := by rw [hUCard]
    _ ≤ 5 := Nat.sub_le_sub_right hCount 11
  have hV : V = H := (Finset.eq_of_subset_of_card_le hHV (hVCard.trans_eq hHCard.symm)).symm
  have hNV : N ⊆ V := hNH.trans hHV
  have hVPrime (p : ℕ) (hp : p ∈ V) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hSeeds (p : ℕ) (hp : p ∈ V \ N) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e :=
    hRole p (hV ▸ hp)
  have hRestCard : (V \ N).card ≤ 3 := calc
    _ = V.card - N.card := Finset.card_sdiff_of_subset hNV
    _ = V.card - 2 := by rw [hNCard]
    _ ≤ 3 := Nat.sub_le_sub_right hVCard 2
  have hRestWeight (p : ℕ) (hp : p ∈ V \ N) : w p = 1 := by
    obtain ⟨hpPrime, hp2⟩ := hVPrime p (Finset.mem_sdiff.mp hp).1
    rcases hSeeds p hp with hBin | hEleven
    · exact binary_weight_of_even_seed hpPrime hp2 (by omega : m % 2 = 0) hBin
    · exact binary_weight_of_even_seed hpPrime hp2 (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hEleven)
  have hRestSum : (∑ p ∈ V \ N, w p) ≤ 3 := by
    simpa only [Finset.sum_congr rfl hRestWeight, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      using hRestCard
  have hTotal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  rw [← Finset.sum_sdiff (f := w) hU] at hTotal
  change m = (∑ p ∈ V, w p) + (∑ p ∈ U, w p) + 379 at hTotal
  rw [← Finset.sum_sdiff (f := w) hNV] at hTotal
  have hNWeight : m - 1386 ≤ ∑ r ∈ N, w r := by
    change (∑ p ∈ U, w p) ≤ 1004 at hUSum
    omega
  obtain ⟨r, hrN, hrMax⟩ := N.exists_max_image w (Finset.card_pos.mp (by omega : 0 < N.card))
  have hrSum : (∑ p ∈ N, w p) ≤ 2 * w r := calc
    _ ≤ ∑ _p ∈ N, w r := Finset.sum_le_sum hrMax
    _ = _ := by simp [hNCard]
  have hrHigh : m / 2 - 700 ≤ w r := by omega
  have hrPow : 2 ^ (m / 2 - 700) ∣ r + 1 :=
    (pow_dvd_pow 2 hrHigh).trans pow_padicValNat_dvd
  have hSupplier (s : ℕ) (hsN : s ∈ N) : ∃ p ∈ P, s + 1 ≤ p ∧ s ∣ p + 1 := by
    have hsP : s ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hNV hsN)).1).1
    obtain ⟨hsPrime, hs2⟩ := hP s hsP
    have hDiv : s ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
      rw [hBalance]
      exact (Finset.dvd_prod_of_mem (fun p => p) hsP).mul_left _
    have hSucc := (hsPrime.dvd_mul.mp hDiv).resolve_left
      (fun hSeed => (hsPrime.dvd_mul.mp hSeed).elim (hNFree s hsN).1 (hNFree s hsN).2)
    obtain ⟨p, hpP, hpDiv⟩ := (hsPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hSucc
    have hTwice := two_mul_le hsPrime hs2 (hP p hpP).1 (hP p hpP).2 hpDiv
    refine ⟨p, hpP, ?_, hpDiv⟩
    have hsLo := hsPrime.two_le
    omega
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b,
      p < 5 * 10 ^ 59 := by decide +kernel
  have hElevenBig {p : ℕ} (hp : p ∈ P) (hLarge : 2 ^ 1351 < p) : p ∈ V := by
    have hBound : (5 * 10 ^ 59 : ℕ) ≤ p := (by decide +kernel : 5 * 10 ^ 59 ≤ 2 ^ 1351).trans hLarge.le
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp, fun hpC =>
      (hCoreSmall b hb p hpC).not_ge hBound⟩, fun hpU => (hUSmall p hpU).not_ge hBound⟩
  obtain ⟨A, B, hFact, hALo, hBLo, hAHi, hBHi, hAMod, hBMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (show 6 ≤ m by omega)
  have hAPos : 0 < A := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hALo
  have hBPos : 0 < B := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hBLo
  have hBinaryCap (p : ℕ) (hp : p ∈ P) (hpSeed : p ∣ 2 ^ m + 1) : p ≤ 2 ^ (m / 2 + 1) := by
    rw [hFact] at hpSeed
    rcases (hP p hp).1.dvd_mul.mp hpSeed with hA | hB
    · exact (Nat.le_of_dvd hAPos hA).trans hAHi
    · exact (Nat.le_of_dvd hBPos hB).trans hBHi
  obtain ⟨p, hp, hpOrd, hpDiv⟩ := hSupplier r hrN
  have hpCut : (2 : ℕ) ^ (m / 2 - 700) ≤ p :=
    (Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hpOrd
  have hpVeryBig : 2 ^ 1351 < p :=
    (Nat.pow_lt_pow_right (by decide) (by omega : 1351 < m / 2 - 700)).trans_le hpCut
  have hpNotN : p ∉ N := by
    intro hpN
    have hrp : r ≠ p := by omega
    have hPair : ({r, p} : Finset ℕ) ⊆ N :=
      Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr hpN)
    have hNPair : N = {r, p} :=
      (Finset.eq_of_subset_of_card_le hPair (by
        rw [hNCard, Finset.card_pair_eq_two_iff.mpr hrp])).symm
    have hChainBound : m - 1386 ≤ w r + w p := by
      simpa [hNPair, hrp] using hNWeight
    obtain ⟨z, hz, hzOrd, _⟩ := hSupplier p hpN
    obtain ⟨hrPrime, hr2⟩ := hVPrime r (hNV hrN)
    have hzBig := two_nonseed_chain_exceeds_seeds hmLo hrPrime hr2 hpDiv hzOrd hChainBound
    have hzNotN : z ∉ N := by
      intro hzN
      rw [hNPair] at hzN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
      rcases hzN with rfl | rfl <;> omega
    rcases hSeeds z (Finset.mem_sdiff.mpr ⟨hElevenBig hz hzBig.2, hzNotN⟩) with hzB | hzF
    · exact hzBig.1.not_ge (hBinaryCap z hz hzB)
    · have hCutLe : (2 : ℕ) ^ (m / 2 - 700) ≤ 2 ^ (m / 2 + 1) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      exact hzBig.1.not_ge ((Nat.le_of_dvd (by positivity) hzF).trans (hRel.le.trans hCutLe))
  have hpBinary : p ∣ 2 ^ m + 1 :=
    (hSeeds p (Finset.mem_sdiff.mpr ⟨hElevenBig hp hpVeryBig, hpNotN⟩)).resolve_right
      fun hpF => hpCut.not_gt ((Nat.le_of_dvd (by positivity) hpF).trans_lt hRel)
  rw [hFact] at hpBinary
  rcases (hP p hp).1.dvd_mul.mp hpBinary with hpA | hpB
  · exact no_sophie_factor_supplier hmLo (hP p hp).1.pos (hVPrime r (hNV hrN)).1.pos
      hAHi hAMod hpA hrPow hpDiv
  · exact no_sophie_factor_supplier hmLo (hP p hp).1.pos (hVPrime r (hNV hrN)).1.pos
      hBHi hBMod hpB hrPow hpDiv

/-- Both short eleven exponents are excluded with at most sixteen simple
exteriors in either far 45-prime core. -/
theorem core45_far_short_eleven_impossible_at_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  dsimp only
  intro hCount
  let m := padicValNat 2 n
  let e := n.factorization 11
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hElevenCap : 1 + 11 ^ e ≤ (2 : ℕ) ^ 1351 := by
    change e = 382 ∨ e = 386 at heShort
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  have hRel : 1 + 11 ^ e < (2 : ℕ) ^ (m / 2 - 700) :=
    hElevenCap.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact core45_far_impossible_of_eleven_lt_binary_relative h hS hm4 he4 hb hCore
    hRel hCount (core45_far_short_eleven_prefix_bounds h hS hm4 he4 hb hCore hAbsent heShort hCount).2
    (core45_far_short_eleven_five_large_with_partition h hS hm4 he4 hb hCore hAbsent heShort hCount)

/-- The exterior count is even, so either short eleven exponent requires at least eighteen. -/
theorem core45_far_short_eleven_eighteen_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    18 ≤ (P \ C).card := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  change 18 ≤ (P \ C).card
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hCoreCard : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  have hC : C.card = 45 := hCoreCard b hb
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP hBalance hm4 he4
  have hSum : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCP
  have hNot : ¬ (P \ C).card ≤ 16 :=
    core45_far_short_eleven_impossible_at_sixteen h hS hm4 he4 hb hCore hAbsent heShort
  omega

/-- Sixteen exteriors leave only the large eleven-exponent case. -/
theorem core45_far_eleven_ge_838_at_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → 838 ≤ n.factorization 11 := by
  dsimp only
  intro hCount
  have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  rcases hCases with h382 | h386 | h838
  · exact (core45_far_short_eleven_impossible_at_sixteen
      h hS hm4 he4 hb hCore hAbsent (Or.inl h382) hCount).elim
  · exact (core45_far_short_eleven_impossible_at_sixteen
      h hS hm4 he4 hb hCore hAbsent (Or.inr h386) hCount).elim
  · exact h838

end OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen
