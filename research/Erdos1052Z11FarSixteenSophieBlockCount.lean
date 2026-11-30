import Erdos1052Z11FarSixteenHalfIndexCounts
import Erdos1052Z11FarSixteenRelativeSeedBound
import Erdos1052Z11SophieCoprimeBinaryHalfFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenSophieBlockCount

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarSixteenHalfIndexCounts (HasCoprimeSplit core45_far_sixteen_seed_block_budget)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11SophieBinarySeedQuotientChain (binary_seed_quotient_chain_with_sophie)
open OMA.Erdos1052Z11ElevenSeedQuotientChain (eleven_seed_quotient_chain)
open OMA.Erdos1052Z11SophieCoprimeBinaryHalfFactors (core45_coprime_binary_half_blocks_with_sophie)
open OMA.Erdos1052Z11CoprimeElevenSeedBlockList (coprime_eleven_seed_block_list)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients
open private prime_power_of_no_coprime_split from Erdos1052Z11CoprimeBinaryHalfFactors

set_option maxRecDepth 13000
set_option maxHeartbeats 5000000

private theorem half_index_count_ge_two_of_split {s : ℕ} (h : HasCoprimeSplit s) :
    2 ≤ s.primeFactorsList.length := by
  obtain ⟨a, d, ha, hd, _, hProd⟩ := h
  have haLen := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil a).mpr ha)
  have hdLen := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil d).mpr hd)
  have hLen := (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) (by omega : d ≠ 0)).length_eq
  rw [hProd, List.length_append] at hLen
  omega

/-- Sophie Germain blocks sharpen the factor counts of both half-exponents. -/
theorem core45_far_sixteen_sophie_half_index_counts {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    let k := s.primeFactorsList.length + t.primeFactorsList.length
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      k ≤ 5 ∧ (HasCoprimeSplit s → k ≤ 3) ∧ (HasCoprimeSplit t → k ≤ 4) ∧
      (HasCoprimeSplit s → ¬ HasCoprimeSplit t) ∧
      (k = 5 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        s = p ^ s.primeFactorsList.length ∧ t = q ^ t.primeFactorsList.length) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  let k := s.primeFactorsList.length + t.primeFactorsList.length
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → k ≤ 5 ∧ (HasCoprimeSplit s → k ≤ 3) ∧
    (HasCoprimeSplit t → k ≤ 4) ∧ (HasCoprimeSplit s → ¬ HasCoprimeSplit t) ∧ _
  intro hCount
  have hm : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have he : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hs : 1 < s := by dsimp only [s]; omega
  have ht : 1 < t := by dsimp only [t]; omega
  have hsExp : 2 * s = m := by dsimp only [s, m]; omega
  have htExp : 2 * t = e := by dsimp only [t, e]; omega
  have hBinaryLow (p : ℕ) (hp : p.Prime) (hDiv : p ∣ s) : 2503 ≤ p :=
    core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hDiv
  have hElevenLow (p : ℕ) (hp : p.Prime) (hDiv : p ∣ t) : 191 ≤ p :=
    Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
      ⟨prod_eq_two_mul h, h.2⟩ hS he4 hm4 (core45_thirteen_not_dvd h hS hm4 he4 hb hCore) hp hDiv
  have hBinaryFactors (p : ℕ) (hp : p ∈ s.primeFactorsList) : Odd p ∧ 2503 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLow := hBinaryLow p hPrime (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLow⟩
  have hElevenFactors (p : ℕ) (hp : p ∈ t.primeFactorsList) : Odd p ∧ 191 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLow := hElevenLow p hPrime (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLow⟩
  obtain ⟨A, hALen, hALarge, hASeed⟩ :=
    binary_seed_quotient_chain_with_sophie hBinaryFactors ((Nat.primeFactorsList_ne_nil s).mpr hs)
  obtain ⟨B, hBLen, hBLarge, hBSeed⟩ := eleven_seed_quotient_chain hElevenFactors
  have hAProd : A.prod = X := by
    rw [Nat.prod_primeFactorsList (by omega : s ≠ 0), hsExp] at hASeed
    change A.prod = (2 ^ m + 1) / 5
    rw [hASeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  have hBProd : B.prod = Y := by
    rw [Nat.prod_primeFactorsList (by omega : t ≠ 0), htExp] at hBSeed
    change B.prod = (1 + 11 ^ e) / 122
    rw [hBSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  have hElevenSize : (10 : ℕ) ^ 264 < 10 ^ 265 := by decide +kernel
  have hBUse (u : ℕ) (hu : u ∈ B) : 10 ^ 264 < u := hElevenSize.trans (hBLarge u hu)
  have hBudget {D E : List ℕ} (hD : D.prod = X) (hE : E.prod = Y)
      (hDL : ∀ d ∈ D, 10 ^ 264 < d) (hEL : ∀ e ∈ E, 10 ^ 264 < e) :
      D.length + E.length ≤ 6 :=
    core45_far_sixteen_seed_block_budget h hS hm4 he4 hb hCore hAbsent hD hE hDL hEL hCount
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  have hNo2 : ¬ 2 ∣ Y := fun hDiv =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp
      (mem_of_prime_dvd_prime_product hPrime Nat.prime_two (hDiv.trans hYDiv))).1).1).1 rfl
  have hNo61 : ¬ 61 ∣ Y := by
    intro hDiv
    have h61T := mem_of_prime_dvd_prime_product hPrime (by decide : Nat.Prime 61) (hDiv.trans hYDiv)
    have h61C : ∀ b ∈ partners, 61 ∈ coreWith2179742219647188991 b := by decide +kernel
    exact (Finset.mem_sdiff.mp h61T).2 (h61C b hb)
  have hBase : k ≤ 5 := by
    have hSlots := hBudget hAProd hBProd hALarge hBUse
    dsimp only [k]
    omega
  have hBin (hSplit : HasCoprimeSplit s) : k ≤ 3 := by
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    obtain ⟨D, hLen, hLarge, hProd⟩ :=
      core45_coprime_binary_half_blocks_with_sophie h hS hm4 he4 hb hCore ha hd had hMul
    have hSlots := hBudget hProd hBProd hLarge hBUse
    change D.length = s.primeFactorsList.length + 3 at hLen
    dsimp only [k]
    omega
  have hEleven (hSplit : HasCoprimeSplit t) : k ≤ 4 := by
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    obtain ⟨E, hLen, hLarge, hProd⟩ :=
      coprime_eleven_seed_block_list he4 ha hd had hMul hElevenLow hNo2 hNo61
    have hFactors := (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) (by omega : d ≠ 0)).length_eq
    rw [hMul, List.length_append] at hFactors
    have hSlots := hBudget hAProd hProd.symm hALarge (fun v hv => hElevenSize.trans (hLarge v hv))
    dsimp only [k]
    omega
  refine ⟨hBase, hBin, hEleven, ?_, ?_⟩
  · intro hB hE
    have h1 := half_index_count_ge_two_of_split hB
    have h2 := half_index_count_ge_two_of_split hE
    have h3 := hBin hB
    dsimp only [k] at h3
    omega
  · intro hEq
    change k = 5 at hEq
    obtain ⟨p, hp, hpPower⟩ := prime_power_of_no_coprime_split hs (fun hSplit => by
      have := hBin hSplit
      omega)
    obtain ⟨q, hq, hqPower⟩ := prime_power_of_no_coprime_split ht (fun hSplit => by
      have := hEleven hSplit
      omega)
    exact ⟨p, q, hp, hq, hpPower, hqPower⟩

end OMA.Erdos1052Z11FarSixteenSophieBlockCount
