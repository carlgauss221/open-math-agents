import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11ShortElevenChainResidue
import Erdos1052Z11ElevenSeedDivisorResiduesAt2446

namespace OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446 (core45_eleven_seed_divisor_mod_of_prime_half)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 11000

def elevenSeed2974 : ℕ := (1 + 11 ^ 2974) / 122

private theorem terminal_residue_at_2974 :
    0 < elevenSeed2974 ∧ elevenSeed2974 ≤ (2 ^ 5143 - 4) * 2 ^ 5139 ∧
      elevenSeed2974 % 2 ^ 5143 + 4 * 2 ^ 5139 < 2 ^ 5143 := by
  decide +kernel

/-- With at most twenty exteriors, the unique large nonseed at eleven
exponent 2974 has successor weight at most 5142. Its eleven-seed supplier
leaves a complementary divisor congruent to one modulo 17844. -/
theorem core45_single_nonseed_2974_weight_le_5142_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2974) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 5142 ∧
        ∃ y ∈ G, ∃ d, r < y ∧ r ∣ y + 1 ∧ elevenSeed2974 = y * d ∧ d % 17844 = 1 := by
  intro P T G m e N hCount hOne
  obtain ⟨r, hrN, y, hy, hOrder, hrDiv, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  have hry := Nat.lt_of_succ_le hOrder
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
  change y ∣ (1 + 11 ^ e) / 122 at hyY
  have hYEq : (1 + 11 ^ e) / 122 = elevenSeed2974 := by simp only [e, he, elevenSeed2974]
  have hySeed : y ∣ elevenSeed2974 := hYEq ▸ hyY
  obtain ⟨d, hProd⟩ := hySeed
  have hdDvd : d ∣ elevenSeed2974 := hProd.symm ▸ Nat.dvd_mul_left d y
  have hdMod : d % 17844 = 1 :=
    core45_eleven_seed_divisor_mod_of_prime_half (s := 1487)
      h hS hm4 he4 hb hCore he (by norm_num) (by decide) (by decide) hdDvd
  change r ∈ N at hrN
  have hSingleton : N = {r} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hOne
    rw [hs] at hrN ⊢
    rw [Finset.mem_singleton.mp hrN]
  let w := padicValNat 2 (r + 1)
  have hwHi : w ≤ 5142 := by
    by_contra! hHigh
    have hPow : (2 : ℕ) ^ 5143 ∣ r + 1 :=
      (pow_dvd_pow 2 (show 5143 ≤ w by omega)).trans pow_padicValNat_dvd
    obtain ⟨hYPos, hYSize, hYRem⟩ := terminal_residue_at_2974
    exact no_terminal_of_chain_of_residue (by decide +kernel) hPow hYPos hYSize hYRem ⟨d, hProd⟩
      (Or.inl ⟨hry, hrDiv⟩)
  exact ⟨r, hSingleton, hwHi, y, hyG, d, hry, hrDiv, hProd, hdMod⟩

#print axioms core45_single_nonseed_2974_weight_le_5142_at_twenty

end OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
