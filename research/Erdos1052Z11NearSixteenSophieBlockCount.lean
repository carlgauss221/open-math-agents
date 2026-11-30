import Erdos1052Z11FarSixteenSophieBlockCount
import Erdos1052Z11NearSixteenSeedBlockBudget
import Erdos1052Z11NearSixteenHalfIndexShapes
import Erdos1052Z11SophieCoprimeBinaryHalfFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenSophieBlockCount

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarSixteenHalfIndexCounts (HasCoprimeSplit)
open OMA.Erdos1052Z11NearSixteenSeedBlockBudget (core45_near_sixteen_seed_block_budget)
open OMA.Erdos1052Z11SophieBinarySeedQuotientChain (binary_seed_quotient_chain_with_sophie_large)
open OMA.Erdos1052Z11ElevenSeedQuotientChain (eleven_seed_quotient_chain_395)
open OMA.Erdos1052Z11SophieCoprimeBinaryHalfFactors (core45_coprime_binary_half_blocks_with_sophie_large)
open OMA.Erdos1052Z11CoprimeElevenSeedBlockList (coprime_eleven_seed_block_list_large)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients

set_option maxRecDepth 13000
set_option maxHeartbeats 5000000

open private half_index_count_ge_two_of_split from Erdos1052Z11FarSixteenSophieBlockCount

/-- Ten short primes and a nonseed leave at most five seed blocks.
The Sophie split then restricts both half-exponents in the close-prime case. -/
theorem core45_near_sixteen_half_index_counts {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    let k := s.primeFactorsList.length + t.primeFactorsList.length
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      k ≤ 4 ∧ ¬ HasCoprimeSplit s ∧ (HasCoprimeSplit t → k ≤ 3) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  let k := s.primeFactorsList.length + t.primeFactorsList.length
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → k ≤ 4 ∧ ¬ HasCoprimeSplit s ∧ (HasCoprimeSplit t → k ≤ 3)
  intro hCount
  have hm : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have he : 382 ≤ e := by rcases heCases with hCase | hCase | hCase <;> omega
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
    binary_seed_quotient_chain_with_sophie_large hBinaryFactors ((Nat.primeFactorsList_ne_nil s).mpr hs)
  obtain ⟨B, hBLen, hBLarge, hBSeed⟩ := eleven_seed_quotient_chain_395 hElevenFactors
  have hAProd : A.prod = X := by
    rw [Nat.prod_primeFactorsList (by omega : s ≠ 0), hsExp] at hASeed
    change A.prod = (2 ^ m + 1) / 5
    rw [hASeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  have hBProd : B.prod = Y := by
    rw [Nat.prod_primeFactorsList (by omega : t ≠ 0), htExp] at hBSeed
    change B.prod = (1 + 11 ^ e) / 122
    rw [hBSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  have hBLarge' (u : ℕ) (hu : u ∈ B) : 10 ^ 266 < u :=
    (by decide +kernel : (10 : ℕ) ^ 266 ≤ 5 * 10 ^ 395).trans_lt (hBLarge u hu)
  have hALarge' (u : ℕ) (hu : u ∈ A) : 10 ^ 266 < u :=
    (by decide +kernel : (10 : ℕ) ^ 266 ≤ 10 ^ 751).trans_lt (hALarge u hu)
  have hBudget {D E : List ℕ} (hD : D.prod = X) (hE : E.prod = Y)
      (hDL : ∀ d ∈ D, 10 ^ 266 < d) (hEL : ∀ e ∈ E, 10 ^ 266 < e) :
      D.length + E.length ≤ 5 :=
    core45_near_sixteen_seed_block_budget h hS hm4 he4 hb hCore hc hcD he hD hE hDL hEL hCount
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
  have hBase : k ≤ 4 := by
    have hSlots := hBudget hAProd hBProd hALarge' hBLarge'
    dsimp only [k]
    omega
  have hBin (hSplit : HasCoprimeSplit s) : False := by
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    obtain ⟨D, hLen, hLarge, hProd⟩ :=
      core45_coprime_binary_half_blocks_with_sophie_large h hS hm4 he4 hb hCore ha hd had hMul
    have hSlots := hBudget hProd hBProd (fun v hv =>
      (by decide +kernel : (10 : ℕ) ^ 266 ≤ 10 ^ 751).trans_lt (hLarge v hv)) hBLarge'
    change D.length = s.primeFactorsList.length + 3 at hLen
    have hsLen := half_index_count_ge_two_of_split
      (show HasCoprimeSplit s from ⟨a, d, ha, hd, had, hMul⟩)
    have htLen := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil t).mpr ht)
    omega
  have hEleven (hSplit : HasCoprimeSplit t) : k ≤ 3 := by
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    obtain ⟨E, hLen, hLarge, hProd⟩ :=
      coprime_eleven_seed_block_list_large he4 ha hd had hMul hElevenLow hNo2 hNo61
    have hFactors := (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) (by omega : d ≠ 0)).length_eq
    rw [hMul, List.length_append] at hFactors
    have hSlots := hBudget hAProd hProd.symm hALarge' (fun v hv =>
      (by decide +kernel : (10 : ℕ) ^ 266 ≤ 10 ^ 394).trans_lt (hLarge v hv))
    dsimp only [k]
    omega
  exact ⟨hBase, hBin, hEleven⟩

/-- The binary half-index is a prime power and the eleven half-index
has at most three prime factors with multiplicity. If it has two distinct
prime factors, they occur once each and the binary half-index is prime. -/
theorem core45_near_sixteen_half_index_shapes {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      (∃ p q a d : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ a ∧ 1 ≤ d ∧ a + d ≤ 4 ∧
        s = p ^ a ∧ t = q ^ d) ∨
      (∃ q r : ℕ, s.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ t = q * r) := by
  intro P s t hCount
  have hm :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have he : 382 ≤ n.factorization 11 := by
    rcases heCases with hCase | hCase | hCase <;> omega
  have hs : 1 < s := by dsimp only [s]; omega
  have ht : 1 < t := by dsimp only [t]; omega
  obtain ⟨hK, hsNo, htSplit⟩ :=
    core45_near_sixteen_half_index_counts h hS hm4 he4 hb hCore hc hcD hCount
  exact OMA.Erdos1052Z11NearSixteenHalfIndexShapes.near_sixteen_half_index_shapes_of_count
    hs ht hK hsNo htSplit

#print axioms core45_near_sixteen_half_index_counts
#print axioms core45_near_sixteen_half_index_shapes

end OMA.Erdos1052Z11NearSixteenSophieBlockCount
