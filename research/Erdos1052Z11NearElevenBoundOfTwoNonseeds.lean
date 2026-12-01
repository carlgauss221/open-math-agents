import Erdos1052Z11NearEighteenNonseedWeight
import Erdos1052Z11NearSevenLargeAtEighteen
import Erdos1052Z11GeneralSupplierObstructions
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11FiveLargeSupportDistribution

namespace OMA.Erdos1052Z11NearElevenBoundOfTwoNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (core45_near_seven_large_at_eighteen)
open OMA.Erdos1052Z11NearEighteenNonseedWeight (core45_near_nonseed_budget_at_seven_large)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2100

/-- With two large nonseeds, a heavy one is supplied from the eleven seed
either directly or via the other nonseed. A two-link chain gives the
stronger lower bound on the terminal supplier. -/
theorem core45_near_eleven_supplier_of_two_nonseeds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 18 → N.card = 2 →
      ∃ r ∈ N, ∃ y ∈ E, (m - 1108) / 2 ≤ w r ∧ r + 1 ≤ y ∧
        (r ∣ y + 1 ∨ ∃ q ∈ N, r + 1 ≤ q ∧ q + 1 ≤ y ∧
          r ∣ q + 1 ∧ q ∣ y + 1 ∧ 2 ^ (m - 1111) < y) := by
  intro P T G m e E N w hCount hTwo
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hSeven : G.card = 7 :=
    core45_near_seven_large_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hBudget : m + N.card ≤ 1111 + ∑ p ∈ N, w p :=
    (core45_near_nonseed_budget_at_seven_large h hS hm4 he4 hb hCore hc hcD hCount hSeven).2.2
  have hHeavy : ∃ r ∈ N, (m - 1108) / 2 ≤ w r := by
    by_contra! hNone
    have hSum : (∑ p ∈ N, w p) ≤ 2 * ((m - 1108) / 2 - 1) := calc
      _ ≤ ∑ _p ∈ N, ((m - 1108) / 2 - 1) := Finset.sum_le_sum fun p hp => by
        have hpWeight := hNone p hp
        omega
      _ = _ := by simp [hTwo]
    omega
  have prime_of_large (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ≠ 2 := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1
    have hpErase := Finset.mem_of_mem_filter _ hpP
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpErase),
      (Finset.mem_erase.mp hpErase).1⟩
  have eleven_mem_of_raw (p : ℕ) (hp : p ∈ G) (hEleven : p ∣ 1 + 11 ^ e) : p ∈ E := by
    have hpBig := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr
      ⟨hp, (eleven_normalized_dvd_iff he4 (prime_of_large p hp).1 hpBig).mpr hEleven⟩
  obtain ⟨r, hrN, hrWeight⟩ := hHeavy
  obtain ⟨hrPrime, hrTwo⟩ := prime_of_large r (Finset.mem_of_mem_filter _ hrN)
  obtain ⟨q, hqG, hrqAfter, hrqDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  by_cases hqEleven : q ∣ 1 + 11 ^ e
  · exact ⟨r, hrN, q, eleven_mem_of_raw q hqG hqEleven, hrWeight, hrqAfter, Or.inl hrqDvd⟩
  have hqNoBinary : ¬ q ∣ 2 ^ m + 1 :=
    high_weight_nonseed_supplier_not_binary hm4 hmLo hrPrime.pos (prime_of_large q hqG).1 hrqDvd
      (by change m / 4 + 6 ≤ w r; omega)
  have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG, hqNoBinary, hqEleven⟩
  have hrq : r ≠ q := by omega
  have hPair : N = {r, q} := by
    have hSubset : ({r, q} : Finset ℕ) ⊆ N :=
      Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr hqN)
    exact (Finset.eq_of_subset_of_card_le hSubset (by rw [hTwo, Finset.card_pair hrq])).symm
  have hPairSum : (∑ p ∈ N, w p) = w r + w q := by rw [hPair, Finset.sum_pair hrq]
  rw [hTwo, hPairSum] at hBudget
  obtain ⟨y, hyG, hqyAfter, hqyDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hqN
  have hyLarge : (2 : ℕ) ^ (m - 1111) < y :=
    two_nonseed_chain_exceeds_bounds hrPrime hrTwo hrqDvd hqyAfter
      (by change m - 1111 + 1 < w r + w q; omega)
  have hyNoBinary : ¬ y ∣ 2 ^ m + 1 := by
    intro hyBinary
    have hyTooBig : (2 : ℕ) ^ (m / 2 + 1) < y :=
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans_lt hyLarge
    obtain ⟨A, D, hFactor, hALo, hDLo, hAHi, hDHi⟩ :=
      binary_seed_two_factor_bounds hm4 (by omega)
    rcases (prime_of_large y hyG).1.dvd_mul.mp (hFactor ▸ hyBinary) with hyA | hyD
    · exact hyTooBig.not_ge ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hALo) hyA).trans hAHi)
    · exact hyTooBig.not_ge ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hDLo) hyD).trans hDHi)
  have hyNoN : y ∉ N := by
    intro hy
    rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy <;> omega
  have hyEleven : y ∣ 1 + 11 ^ e := by
    by_contra hyNoEleven
    exact hyNoN (Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hyNoEleven⟩)
  exact ⟨r, hrN, y, eleven_mem_of_raw y hyG hyEleven, hrWeight, by omega,
    Or.inr ⟨q, hqN, hrqAfter, hqyAfter, hrqDvd, hqyDvd, hyLarge⟩⟩

/-- Two large nonseeds force a lower bound on the eleven seed in terms of
the binary valuation and, in particular, at least 566 factors of eleven. -/
theorem core45_near_eleven_lower_of_two_nonseeds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card = 2 →
      566 ≤ e ∧ 122 * 2 ^ ((m - 1108) / 2) ≤ 1 + 11 ^ e := by
  intro P T G m e N hCount hTwo
  let Y := (1 + 11 ^ e) / 122
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, _, y, hyE, hrWeight, hrAfter, _⟩ :=
    core45_near_eleven_supplier_of_two_nonseeds h hS hm4 he4 hb hCore hc hcD hCount hTwo
  change (m - 1108) / 2 ≤ padicValNat 2 (r + 1) at hrWeight
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hYPos : 0 < Y := Nat.div_pos
    ((by decide : (122 : ℕ) ≤ 1 + 11 ^ 2).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega)) 1))
    (by decide)
  have hyBound : y ≤ Y := Nat.le_of_dvd hYPos (Finset.mem_filter.mp hyE).2
  have hrPower : (2 : ℕ) ^ ((m - 1108) / 2) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) ((pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd)
  have hYScale : 122 * Y ≤ 1 + 11 ^ e := by
    rw [Nat.mul_comm 122 Y]
    exact Nat.div_mul_le_self _ _
  have hPower : 122 * 2 ^ ((m - 1108) / 2) ≤ 1 + 11 ^ e :=
    (Nat.mul_le_mul_left 122 (hrPower.trans (hrAfter.trans hyBound))).trans hYScale
  refine ⟨?_, hPower⟩
  by_contra! heSmall
  have heCut : e ≤ 562 := by omega
  have hSeedHi : 1 + 11 ^ e ≤ 1 + (11 : ℕ) ^ 562 :=
    Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heCut) 1
  have hSeedLo : 122 * (2 : ℕ) ^ 1949 ≤ 1 + 11 ^ e :=
    (Nat.mul_le_mul_left 122 (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans hPower
  exact (by decide +kernel : 1 + (11 : ℕ) ^ 562 < 122 * 2 ^ 1949).not_ge (hSeedLo.trans hSeedHi)

#print axioms core45_near_eleven_supplier_of_two_nonseeds
#print axioms core45_near_eleven_lower_of_two_nonseeds

end OMA.Erdos1052Z11NearElevenBoundOfTwoNonseeds
