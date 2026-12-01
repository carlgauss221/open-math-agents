import Erdos1052Z11NearFourLargeBinaryFactors
import Erdos1052Z11ElevenSeedFermat
import Erdos1052Z11SmallSeedPrimePacking
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenHalfPrimeAtEighteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourLargeBinaryFactors (core45_near_four_large_binary_factors_at_eighteen)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearEighteenExponentWindow (core45_near_eighteen_exponent_window)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog (nearSevenLargeElevenPrimeIndices)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ElevenSeedFermat (eleven_seed_191_not_prime eleven_seed_193_not_prime)
open private two_le_support_card from Erdos1052Z11SmallSeedPrimePacking
open private eleven_base_dvd from Erdos1052Z11NearEighteenLargeSeedProducts

set_option exponentiation.threshold 5000

private theorem eleven_two_factor_no_composite_proper_index {E : Finset ℕ} {e d : ℕ}
    (he : e % 4 = 2) (hPrimes : ∀ p ∈ E, p.Prime)
    (hProduct : (∏ p ∈ E, p) = (1 + (11 : ℕ) ^ e) / 122)
    (hCount : E.card ≤ 2) (hdOdd : Odd d) (hdDvd : d ∣ e) (hdLt : 2 * d < e)
    (hLo : 1 < (1 + (11 : ℕ) ^ (2 * d)) / 122)
    (hComp : ¬ Nat.Prime ((1 + (11 : ℕ) ^ (2 * d)) / 122)) : False := by
  let Yd : ℕ := (1 + 11 ^ (2 * d)) / 122
  let F := E.filter (fun p => p ∣ Yd)
  have hd4 : (2 * d) % 4 = 2 := by have := Nat.odd_iff.mp hdOdd; omega
  have hRaw : 1 + (11 : ℕ) ^ (2 * d) ∣ 1 + 11 ^ e := by
    simpa only [Nat.add_comm 1] using pow_add_one_dvd_of_odd_index (a := 11) he hdOdd hdDvd
  have hFactor : Yd ∣ ∏ p ∈ E, p := by
    rw [hProduct]
    exact Nat.div_dvd_div (eleven_base_dvd hd4) hRaw
  have hSmall : Yd < (1 + (11 : ℕ) ^ e) / 122 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 122)
    change 122 * ((1 + 11 ^ (2 * d)) / 122) < 122 * ((1 + 11 ^ e) / 122)
    rw [Nat.mul_div_cancel' (eleven_base_dvd hd4), Nat.mul_div_cancel' (eleven_base_dvd he)]
    exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) hdLt) _
  have hF : 2 ≤ F.card := two_le_support_card hPrimes hFactor hLo hComp
  have hFull : F = E := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hCount.trans hF)
  have hFProduct : (∏ p ∈ F, p) = Yd := prime_divisor_filter_product_eq hPrimes hFactor
  rw [hFull, hProduct] at hFProduct
  exact hSmall.ne hFProduct.symm

/-- The three remaining composite eleven half-indices each contain a proper
composite normalized factor, requiring at least three large eleven factors. -/
theorem core45_near_eleven_half_prime_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let e := n.factorization 11
    T.card ≤ 18 → (e / 2).Prime ∧ e / 2 ∈ nearSevenLargeElevenPrimeIndices := by
  intro P T e hCount
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  obtain ⟨hB, hN, _, _, _⟩ :=
    core45_near_four_large_binary_factors_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨_, _, _, _, hProduct, _, _, hTotal, _, _, _, _, _⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change 4 ≤ B.card at hB
  change 1 ≤ N.card at hN
  change (∏ p ∈ E, p) = (1 + (11 : ℕ) ^ e) / 122 at hProduct
  change B.card + E.card + N.card = 7 at hTotal
  have hE : E.card ≤ 2 := by omega
  have hPrimeE (p : ℕ) (hp : p ∈ E) : p.Prime :=
    have hpG : p ∈ G := (Finset.mem_filter.mp hp).1
    have hpT : p ∈ T := (Finset.mem_filter.mp hpG).1
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  change e % 4 = 2 at he4
  have heEq : e = 2 * (e / 2) := by omega
  obtain ⟨_, _, _, _, _, _, hCases⟩ :=
    core45_near_eighteen_exponent_window h hS hm4 he4 hb hCore hc hcD hCount
  change ((e / 2).Prime ∧ e / 2 ∈ nearSevenLargeElevenPrimeIndices) ∨
    e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2 at hCases
  rcases hCases with hPrime | h191 | hMixed | h193
  · exact hPrime
  · have hExact : e = 2 * 191 ^ 2 := heEq.trans (congrArg (2 * ·) h191)
    exact (eleven_two_factor_no_composite_proper_index (d := 191) he4 hPrimeE hProduct hE
      (by decide) (by rw [hExact]; decide) (by rw [hExact]; decide)
      (by decide +kernel) eleven_seed_191_not_prime).elim
  · have hExact : e = 2 * (191 * 193) := heEq.trans (congrArg (2 * ·) hMixed)
    exact (eleven_two_factor_no_composite_proper_index (d := 191) he4 hPrimeE hProduct hE
      (by decide) (by rw [hExact]; decide) (by rw [hExact]; decide)
      (by decide +kernel) eleven_seed_191_not_prime).elim
  · have hExact : e = 2 * 193 ^ 2 := heEq.trans (congrArg (2 * ·) h193)
    exact (eleven_two_factor_no_composite_proper_index (d := 193) he4 hPrimeE hProduct hE
      (by decide) (by rw [hExact]; decide) (by rw [hExact]; decide)
      (by decide +kernel) eleven_seed_193_not_prime).elim

#print axioms core45_near_eleven_half_prime_at_eighteen

end OMA.Erdos1052Z11NearElevenHalfPrimeAtEighteen
