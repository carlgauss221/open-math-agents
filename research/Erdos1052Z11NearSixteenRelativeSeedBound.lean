import Erdos1052Z11NearFourBlocksElevenPrefix
import Erdos1052Z11NearTwoNonseedsOfRelative
import Erdos1052Z11ThreeSeedBlocksWithTwoNonseeds
import Erdos1052Z11NearSixteenRelativeSupplierObstruction
import Erdos1052Z11ElevenSquareSeedBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenRelativeSeedBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11NearSixteenTenSmallExteriors (near_sixteen_ten_small_exteriors)
open OMA.Erdos1052Z11NearFourBlocksElevenPrefix (core45_near_eleven_small_of_five_large)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11NearTwoNonseedsOfRelative (core45_near_two_nonseeds_of_relative)
open OMA.Erdos1052Z11ThreeSeedBlocksWithTwoNonseeds
  (three_large_seed_blocks_and_two_nonseeds three_seed_blocks_cover_complement_of_two_nonseeds)
open OMA.Erdos1052Z11NearSixteenRelativeSupplierObstruction
  (core45_near_impossible_of_eleven_lt_binary_relative)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 3000

/-- A short eleven seed would force two nonseeds, whose suppliers cannot fit
alongside the three seed representatives. -/
theorem core45_near_sixteen_relative_seed_bound {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let m := padicValNat 2 n
    let e := n.factorization 11
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      2 ^ (m / 2 - 735) ≤ 1 + 11 ^ e ∧ m ≤ 7 * e + 1470 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  change T.card ≤ 16 → 2 ^ (s - 735) ≤ 1 + 11 ^ e ∧ m ≤ 7 * e + 1470
  intro hCount
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsLo : 2503 ≤ s := by dsimp only [s, m]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s, m]; omega)
  have hmEq : 2 * s = m := by dsimp only [s, m]; omega
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have he382 : 382 ≤ e := by rcases heCases with he | he | he <;> omega
  have hRelative : (2 : ℕ) ^ (s - 735) ≤ 1 + 11 ^ e := by
    by_contra! hRel
    obtain ⟨U, hU, hUCard, hUSmall, hUWeight, hUProd⟩ :=
      near_sixteen_ten_small_exteriors h hS hm4 he4 hb hCore hc hcD he382 hCount
    obtain ⟨N, hN, hNCard, hNData⟩ := core45_near_two_nonseeds_of_relative
      h hS hm4 he4 hb hCore hRel hCount hU hUCard hUSmall hUWeight
    obtain ⟨a, g, hAB, haLo, hgLo, _, _, _, _⟩ :=
      normalized_sophie_binary_blocks hsOdd hsLo
    let Y := (1 + 11 ^ e) / 122
    let D : List ℕ := [a,g,Y]
    have h5Size : (5 : ℕ) * (5 * 10 ^ 395) < 2 ^ (s - 1) :=
      (by decide +kernel : (5 : ℕ) * (5 * 10 ^ 395) < 2 ^ 2502).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have hYSize : 5 * 10 ^ 395 < Y :=
      (by decide +kernel : (5 : ℕ) * 10 ^ 395 < (1 + 11 ^ 382) / 122).trans_le
        (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he382) 1))
    have hDSize (p : ℕ) (hp : p ∈ D) : 5 * 10 ^ 395 < p := by
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact Nat.lt_of_mul_lt_mul_left (h5Size.trans_le haLo)
      · exact Nat.lt_of_mul_lt_mul_left (h5Size.trans_le hgLo)
      · exact hYSize
    have hDProd : D.prod = ((2 ^ m + 1) / 5) * Y := by
      rw [← hmEq, hAB]
      simp [D, mul_assoc]
    have hDvd : D.prod ∣ ∏ p ∈ T, p := by
      rw [hDProd]
      exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
    have hBinaryDvd : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 :=
      Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
    have h122 : 122 ∣ 1 + 11 ^ e := by
      calc
        (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
          Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
        _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
    have hElevenDvd : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
    obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
    have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
    have hNNo (r : ℕ) (hr : r ∈ N) : ¬ r ∣ D.prod := by
      intro hrDiv
      rw [hDProd] at hrDiv
      obtain ⟨_, hrNoBin, hrNoEleven⟩ := hNData r hr
      rcases (hPrime r (Finset.mem_sdiff.mp (hN hr)).1).dvd_mul.mp hrDiv with hBin | hEleven
      · exact hrNoBin (hBin.trans hBinaryDvd)
      · exact hrNoEleven (hEleven.trans hElevenDvd)
    obtain ⟨H, hH, hHCard, hHBig⟩ := three_large_seed_blocks_and_two_nonseeds
      hU hN hPrime hCount hUCard hUProd hNCard (fun r hr => (hNData r hr).1) hNNo
      (by rfl : D.length = 3) hDSize hDvd
    obtain ⟨V, hV, hVCard, hVSmall, hVWeight, hVProd⟩ :=
      core45_near_eleven_small_of_five_large h hS hm4 he4 hb hCore hc hcD he382
        hCount hH hHCard hHBig
    have hNV : N ⊆ T \ V := fun r hr => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (hN hr)).1, fun hrV => (hVSmall r hrV).not_ge (hNData r hr).1.le⟩
    have hRole (p : ℕ) (hp : p ∈ (T \ V) \ N) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e := by
      have hpDvd := three_seed_blocks_cover_complement_of_two_nonseeds
        hV hNV hPrime hCount hVCard hVProd hNCard hNNo (by rfl : D.length = 3) hDSize hDvd p hp
      rw [hDProd] at hpDvd
      have hpT := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
      exact ((hPrime p hpT).dvd_mul.mp hpDvd).imp
        (fun hd => hd.trans hBinaryDvd) (fun hd => hd.trans hElevenDvd)
    exact core45_near_impossible_of_eleven_lt_binary_relative h hS hm4 he4 hb hCore
      hRel hCount hV hVCard hVSmall hVWeight hNV hNCard (fun r hr => (hNData r hr).2) hRole
  have heUpper : (11 : ℕ) ^ e < 2 ^ (7 * (e / 2)) := calc
    _ = (11 ^ 2) ^ (e / 2) := by rw [← pow_mul]; congr 1; omega
    _ < ((2 : ℕ) ^ 7) ^ (e / 2) :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    _ = _ := (pow_mul _ _ _).symm
  have heUpper' : (1 : ℕ) + 11 ^ e ≤ 2 ^ (7 * (e / 2)) := by
    rw [Nat.add_comm]
    exact Nat.succ_le_of_lt heUpper
  have hExp : s - 735 ≤ 7 * (e / 2) :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (hRelative.trans heUpper')
  exact ⟨hRelative, by omega⟩

/-- The relative seed bound excludes the two eleven exponents below 838. -/
theorem core45_near_sixteen_eleven_ge_838 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → 838 ≤ n.factorization 11 := by
  dsimp only
  intro hCount
  have hm := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hRel := (core45_near_sixteen_relative_seed_bound h hS hm4 he4 hb hCore hc hcD hCount).2
  rcases (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2 with he | he | he <;> omega

#print axioms core45_near_sixteen_relative_seed_bound
#print axioms core45_near_sixteen_eleven_ge_838

end OMA.Erdos1052Z11NearSixteenRelativeSeedBound
