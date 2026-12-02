import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11ShortElevenChainResidue
import Erdos1052Z11ElevenSeedDivisorResiduesAt2446

namespace OMA.Erdos1052Z11SingleNonseedWeightCut2998And3022AtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446 (core45_eleven_seed_divisor_mod_of_prime_half)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 11000

private theorem terminal_residue_at_2998 :
    let Y : ℕ := (1 + 11 ^ 2998) / 122
    5 ≤ (2 : ℕ) ^ 5185 ∧ 0 < Y ∧ Y ≤ (2 ^ 5185 - 4) * 2 ^ 5180 ∧
      Y % 2 ^ 5185 + 4 * 2 ^ 5180 < 2 ^ 5185 := by
  decide +kernel

private theorem terminal_residue_at_3022 :
    let Y : ℕ := (1 + 11 ^ 3022) / 122
    5 ≤ (2 : ℕ) ^ 5226 ∧ 0 < Y ∧ Y ≤ (2 ^ 5226 - 4) * 2 ^ 5222 ∧
      Y % 2 ^ 5226 + 4 * 2 ^ 5222 < 2 ^ 5226 := by
  decide +kernel

private theorem terminal_weight_lt_of_residue {r y Y k B : ℕ}
    (hM : 5 ≤ (2 : ℕ) ^ k) (hYPos : 0 < Y) (hYBound : Y ≤ (2 ^ k - 4) * B)
    (hYResidue : Y % 2 ^ k + 4 * B < 2 ^ k) (hy : y ∣ Y)
    (hOrder : r < y) (hLink : r ∣ y + 1) : padicValNat 2 (r + 1) < k := by
  by_contra! hHigh
  have hPow : (2 : ℕ) ^ k ∣ r + 1 := (pow_dvd_pow 2 hHigh).trans pow_padicValNat_dvd
  exact no_terminal_of_chain_of_residue hM hPow hYPos hYBound hYResidue hy
    (Or.inl ⟨hOrder, hLink⟩)

/-- At eleven exponents 2998 and 3022, the unique large nonseed has successor weight at most
5184 and 5225 respectively. The complementary seed divisor has residue one modulo twelve times
the eleven half-exponent. -/
theorem core45_single_nonseed_early_eleven_weights_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2998 ∨ n.factorization 11 = 3022) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → N.card = 1 →
      ∃ r, N = {r} ∧
        ((e = 2998 ∧ padicValNat 2 (r + 1) ≤ 5184) ∨
          (e = 3022 ∧ padicValNat 2 (r + 1) ≤ 5225)) ∧
        ∃ y ∈ G, ∃ d, r < y ∧ r ∣ y + 1 ∧ (1 + 11 ^ e) / 122 = y * d ∧
          d % (12 * (e / 2)) = 1 := by
  intro P T G m e N hCount hOne
  obtain ⟨r, hrN, y, hy, hOrder, hrDiv, _, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  have hry := Nat.lt_of_succ_le hOrder
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
  change y ∣ (1 + 11 ^ e) / 122 at hyY
  obtain ⟨d, hProd⟩ := hyY
  have hdDvd : d ∣ (1 + 11 ^ e) / 122 := hProd.symm ▸ Nat.dvd_mul_left d y
  change r ∈ N at hrN
  have hSingleton : N = {r} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hOne
    rw [hs] at hrN ⊢
    rw [Finset.mem_singleton.mp hrN]
  change e = 2998 ∨ e = 3022 at he
  refine ⟨r, hSingleton, ?_, y, hyG, d, hry, hrDiv, hProd, ?_⟩
  · rcases he with h2998 | h3022
    · obtain ⟨hM, hYPos, hYSize, hYRem⟩ := terminal_residue_at_2998
      have hyDvd : y ∣ (1 + 11 ^ (2998 : ℕ)) / 122 := ⟨d, by simpa only [h2998] using hProd⟩
      exact Or.inl ⟨h2998, Nat.le_of_lt_succ
        (terminal_weight_lt_of_residue hM hYPos hYSize hYRem hyDvd hry hrDiv)⟩
    · obtain ⟨hM, hYPos, hYSize, hYRem⟩ := terminal_residue_at_3022
      have hyDvd : y ∣ (1 + 11 ^ (3022 : ℕ)) / 122 := ⟨d, by simpa only [h3022] using hProd⟩
      exact Or.inr ⟨h3022, Nat.le_of_lt_succ
        (terminal_weight_lt_of_residue hM hYPos hYSize hYRem hyDvd hry hrDiv)⟩
  · rcases he with h2998 | h3022
    · rw [h2998] at hdDvd ⊢
      exact core45_eleven_seed_divisor_mod_of_prime_half (s := 1499)
        h hS hm4 he4 hb hCore h2998 (by norm_num) (by decide) (by decide) hdDvd
    · rw [h3022] at hdDvd ⊢
      exact core45_eleven_seed_divisor_mod_of_prime_half (s := 1511)
        h hS hm4 he4 hb hCore h3022 (by norm_num) (by decide) (by decide) hdDvd

#print axioms core45_single_nonseed_early_eleven_weights_at_twenty

end OMA.Erdos1052Z11SingleNonseedWeightCut2998And3022AtTwenty
