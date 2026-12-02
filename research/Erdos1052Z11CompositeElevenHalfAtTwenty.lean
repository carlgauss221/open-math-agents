import Erdos1052Z11CompositeElevenHalfDataAtTwenty
import Erdos1052Z11ElevenHalfSmallChainDivisors
import Erdos1052Z11Core45BetterBoundsAtTwenty
import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052OddIndexPowerDivisibility

namespace OMA.Erdos1052Z11CompositeElevenHalfAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_bounds_at_twenty_refined)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11ElevenHalfSmallChainDivisors (core45_exclude_small_chain_half_divisors)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open Erdos1052ElevenExponentExclusions
  (ProductPerfect eleven_half_prime_dvd_ge_191 excluded_additional_half_exponent_divisors)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private theorem divisor_witness_excludes_index {n b s : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hExcluded : s ∈ divisorExclusions) : ¬ s ∣ n.factorization 11 / 2 := by
  intro hs
  obtain ⟨hOdd,d,hdLo,hdHi,hdDvd⟩ := odd_index_divisor_witness hExcluded
  have hEven : 2 * (n.factorization 11 / 2) = n.factorization 11 := by omega
  have hDiv : s ∣ n.factorization 11 := hEven ▸ hs.mul_left 2
  have hSeed : 1 + (11 : ℕ) ^ (2 * s) ∣ 1 + 11 ^ n.factorization 11 := by
    simpa only [Nat.add_comm 1] using pow_add_one_dvd_of_odd_index (a := 11) he4 hOdd hDiv
  exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hdLo hdHi).2
    (Nat.dvd_div_of_mul_dvd (hdDvd.trans hSeed))

/-- In the twenty-exterior range, a composite half-index of the eleven
exponent belongs to the certified list. -/
theorem core45_eleven_half_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let t := n.factorization 11 / 2
    T.card ≤ 20 → t.Prime ∨ t ∈ compositeElevenHalfIndicesAtTwenty := by
  intro P T t hCount
  by_cases htPrime : t.Prime
  · exact Or.inl htPrime
  right
  have heCap := (core45_bounds_at_twenty_refined h hS hm4 he4 hb hCore hCount).2.1
  have htHi : t ≤ 245817 := by dsimp only [t]; omega
  have htLo : 1 < t := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    dsimp only [t]
    omega
  have hProduct : ProductPerfect n := ⟨prod_eq_two_mul h,h.2⟩
  have hNo13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
  have hFloor {p : ℕ} (hp : p.Prime) (hpDvd : p ∣ t) : 191 ≤ p :=
    eleven_half_prime_dvd_ge_191 hProduct hS he4 hm4 hNo13 hp hpDvd
  obtain ⟨h521,h613,h641,h827⟩ := core45_exclude_small_chain_half_divisors h hS hm4 he4 hb hCore
  have hPossible {p : ℕ} (hp : p.Prime) (hpDvd : p ∣ t) (hpHi : p ≤ 1287) :
      p ∈ possibleFactors := by
    rcases bounded_prime_factor_cases ⟨p,Nat.lt_succ_of_le hpHi⟩ hp (hFloor hp hpDvd) with
      hKeep | hOld | hChain | hDivisor
    · exact hKeep
    · exact (excluded_additional_half_exponent_divisors hProduct hS he4 hm4 hNo13 p hOld hpDvd).elim
    · simp only [chainExclusions, Finset.mem_insert, Finset.mem_singleton] at hChain
      rcases hChain with rfl | rfl | rfl | rfl
      · exact (h521 hpDvd).elim
      · exact (h613 hpDvd).elim
      · exact (h641 hpDvd).elim
      · exact (h827 hpDvd).elim
    · exact (divisor_witness_excludes_index h hS hm4 he4 hb hCore hDivisor hpDvd).elim
  obtain ⟨p,hp,k,hpk⟩ := Nat.exists_prime_and_dvd htLo.ne'
  have hpDvd : p ∣ t := ⟨k,hpk⟩
  have hk : k ≠ 1 := by
    intro hk
    apply htPrime
    have hEq : t = p := by simpa only [hk, mul_one] using hpk
    exact hEq.symm ▸ hp
  obtain ⟨q,hq,r,hqr⟩ := Nat.exists_prime_and_dvd hk
  have hFactor : t = p * (q * r) := hpk.trans (congrArg (p * ·) hqr)
  have hqDvd : q ∣ t := by
    rw [hpk]
    exact (show q ∣ k from ⟨r,hqr⟩).mul_left p
  have hpLo := hFloor hp hpDvd
  have hqLo := hFloor hq hqDvd
  have hrOne : r = 1 := by
    by_contra hr
    obtain ⟨a,ha,haDvd⟩ := Nat.exists_prime_and_dvd hr
    have hrPos : 0 < r := by
      by_contra! hZero
      rw [Nat.eq_zero_of_le_zero hZero, mul_zero, mul_zero] at hFactor
      omega
    have haT : a ∣ t := by
      rw [hFactor]
      exact (haDvd.mul_left q).mul_left p
    have hrLo : 191 ≤ r := (hFloor ha haT).trans (Nat.le_of_dvd hrPos haDvd)
    have hTooLarge : 191 * (191 * 191) ≤ t :=
      hFactor.symm ▸ Nat.mul_le_mul hpLo (Nat.mul_le_mul hqLo hrLo)
    omega
  have hPair : t = p * q := by simpa only [hrOne,mul_one] using hFactor
  have hpHi : p ≤ 1287 := by
    by_contra! hpLarge
    have hTooLarge : 1288 * 191 ≤ t :=
      hPair.symm ▸ Nat.mul_le_mul (Nat.succ_le_of_lt hpLarge) hqLo
    omega
  have hqHi : q ≤ 1287 := by
    by_contra! hqLarge
    have hTooLarge : 191 * 1288 ≤ t :=
      hPair.symm ▸ Nat.mul_le_mul hpLo (Nat.succ_le_of_lt hqLarge)
    omega
  rcases bounded_product_cases p (hPossible hp hpDvd hpHi) q (hPossible hq hqDvd hqHi)
      (hPair ▸ htHi) with hKeep | hExcluded
  · exact hPair.symm ▸ hKeep
  · exact (divisor_witness_excludes_index h hS hm4 he4 hb hCore
      (hPair.symm ▸ hExcluded) (dvd_refl t)).elim

#print axioms core45_eleven_half_cases_at_twenty

end OMA.Erdos1052Z11CompositeElevenHalfAtTwenty
