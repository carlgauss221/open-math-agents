import Erdos1052Z11MixedSupplierBudgetWithOneEleven
import Erdos1052Z11DoubleBlockMixedPower486
import Erdos1052Z11BinaryLinkInDoubleSophieBlock
import Erdos1052Z11SixLargeSophie486Checks
import Erdos1052Z11SixLargeBinaryCap8050
import Erdos1052Z11Core45SixLargeSeedCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11SixLargeSophie486 (six_large_sophie486_checks)
open OMA.Erdos1052Z11SixLargeSophie486Data (SophieBlock486Checks)
open OMA.Erdos1052Z11SixLargeBinaryCap8050 (core45_binary_cases_of_le_8050_at_twenty)
open OMA.Erdos1052Z11DoubleBlockMixedPower486 (double_block_mixed_power_le_486)
open OMA.Erdos1052Z11MixedSupplierBudgetWithOneEleven
  (core45_mixed_supplier_budget_with_one_eleven_at_twenty)
open private block_support_split from Erdos1052Z11BinaryLinkInDoubleSophieBlock
open private distinct_mate_of_card_two from Erdos1052Z11Core45SixLargeTwoNonseedLinks

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 3700

private theorem binary_le_8050_of_double_block_mixed_power {m Q : ℕ} (hm4 : m % 4 = 2)
    (hSupplier : Q ≤ 11 ^ 485 * 2 ^ (m / 2 + 4))
    (hBudget : (2 : ℕ) ^ (m - 383) ≤ (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * Q)) :
    m ≤ 8050 := by
  by_contra! hm
  let s := m / 2
  have hmSplit : m - 383 = s + (s - 383) := by dsimp only [s]; omega
  have hPower : (2 : ℕ) ^ (m - 383) ≤ 2 ^ s * (11 ^ 565 * 2 ^ 18 * 10 ^ 503) := calc
    _ ≤ (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * Q) := hBudget
    _ ≤ (2 ^ 14 * 10 ^ 503) * (11 ^ 80 * (11 ^ 485 * 2 ^ (s + 4))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSupplier)
    _ = _ := by
      rw [pow_add (2 : ℕ) s 4,
        show (11 : ℕ) ^ 565 = 11 ^ 80 * 11 ^ 485 by exact pow_add (11 : ℕ) 80 485,
        show (2 : ℕ) ^ 18 = 2 ^ 14 * 2 ^ 4 by exact pow_add (2 : ℕ) 14 4]
      ac_rfl
  rw [hmSplit, pow_add] at hPower
  have hReduced := Nat.le_of_mul_le_mul_left hPower (Nat.pow_pos (by decide))
  have hLower : (2 : ℕ) ^ 3644 ≤ 2 ^ (s - 383) :=
    Nat.pow_le_pow_right (by decide) (by dsimp only [s]; omega)
  exact (by decide +kernel : 11 ^ 565 * 2 ^ 18 * 10 ^ 503 < (2 : ℕ) ^ 3644).not_ge
    (hLower.trans hReduced)

/-- A binary supplier in the Sophie Germain block with two large primes
forces the two smaller binary exponents and the opposite-block support
conditions, starting from the twenty-exterior profile itself. -/
theorem core45_binary_link_in_double_sophie_block_cases_at_twenty {n b p q : ℕ} (negative : Bool)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun x => x ∣ X)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    let L := S.filter (fun x => x ∣ X)
    let I := S.filter (fun x => x ∣ block m (!negative))
    T.card ≤ 20 → G.card = 6 → B.card = 3 → N.card = 2 →
      p ∈ B → q ∈ N → q ∣ p + 1 → p ∣ block m negative →
      (B.filter (fun x => x ∣ block m negative)).card = 2 →
      (m = 5314 ∨ m = 5318) ∧ 3 ≤ I.card ∧ L.card - I.card ≤ 1 ∧
        ∃ u ∈ B, (B.filter (fun x => x ∣ block m (!negative))) = {u} ∧
          11 ^ 100 ∣ u + 1 ∧
          ((∀ c ∈ closePrimes, ¬ c ∣ n) → 4 ≤ I.card ∧ L = I ∧ 11 ^ 156 ∣ u + 1) := by
  intro P T S G m e X B N L I hCount hG hB hN hpB hqN hqDvd hpD hd
  let E := G.filter (fun x => x ∣ (1 + 11 ^ e) / 122)
  let s := m / 2
  let A := block m (!negative)
  let D := block m negative
  let U := G.filter (fun x => x ∣ A)
  let V := G.filter (fun x => x ∣ D)
  let J := S.filter (fun x => x ∣ A)
  let K := S.filter (fun x => x ∣ D)
  let d := ∏ x ∈ J, x
  let t := ∏ x ∈ K, x
  have hE : E.card = 1 := by
    have hPartitions := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
    change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
      (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hPartitions
    omega
  have hs := (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).1
  obtain ⟨hX, hPlus, hMinus⟩ := six_large_sophie486_checks hs
  change m % 4 = 2 at hm4
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  change (2 ^ (2 * s) + 1) / 5 = _ at hX
  rw [hmEq] at hX
  have hBlocks : A * D = X ∧ SophieBlock486Checks s A ∧ SophieBlock486Checks s D := by
    cases negative
    · exact ⟨(Nat.mul_comm _ _).trans hX.symm, hMinus, hPlus⟩
    · exact ⟨hX.symm, hPlus, hMinus⟩
  obtain ⟨hAD, hA, hD⟩ := hBlocks
  have hPrimeT (x : ℕ) (hx : x ∈ T) : x.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hx).1))
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hxS hxG =>
    (Finset.mem_filter.mp hxG).2.not_ge (Finset.mem_filter.mp hxS).2
  have hTPart : S ∪ G = T := by
    ext x
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hXDvd : X ∣ ∏ x ∈ T, x :=
    (dvd_mul_right _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hADDvd : A * D ∣ ∏ x ∈ T, x := hAD.symm ▸ hXDvd
  have hADCoprime := coprime_of_mul_dvd_prime_product hPrimeT hADDvd
  obtain ⟨hBPart, hUV⟩ : B = U ∪ V ∧ Disjoint U V :=
    block_support_split (fun x hx => hPrimeT x (hGT hx)) hAD hADCoprime
  have hVFilter : B.filter (fun x => x ∣ D) = V := by
    ext x
    simp only [B, V, Finset.mem_filter]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx =>
      ⟨⟨hx.1, hx.2.trans (hAD ▸ dvd_mul_left D A)⟩, hx.2⟩⟩
  change (B.filter (fun x => x ∣ D)).card = 2 at hd
  have hVCard : V.card = 2 := by simpa only [hVFilter] using hd
  have hUSum : U.card + V.card = 3 := by rw [← Finset.card_union_of_disjoint hUV, ← hBPart, hB]
  obtain ⟨u, hU⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
  have hpV : p ∈ V := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpB).1, hpD⟩
  obtain ⟨v, hvV, hpv, hV⟩ := distinct_mate_of_card_two hVCard hpV
  have hAFactor := prime_divisor_filter_product_eq hPrimeT ((dvd_mul_right A D).trans hADDvd)
  rw [← hTPart, Finset.filter_union] at hAFactor
  change (∏ x ∈ J ∪ U, x) = A at hAFactor
  have hJU : Disjoint J U := hSG.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.prod_union hJU, hU, Finset.prod_singleton] at hAFactor
  have hAShape : A = u * d := hAFactor.symm.trans (Nat.mul_comm _ _)
  have hDFactor := prime_divisor_filter_product_eq hPrimeT ((dvd_mul_left D A).trans hADDvd)
  rw [← hTPart, Finset.filter_union] at hDFactor
  change (∏ x ∈ K ∪ V, x) = D at hDFactor
  have hKV : Disjoint K V := hSG.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.prod_union hKV, hV, Finset.prod_pair hpv] at hDFactor
  have hDShape : D = p * v * t := hDFactor.symm.trans (Nat.mul_comm _ _)
  have hSmall := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hdCap : d ≤ 10 ^ 503 :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _ : J ⊆ S)
      fun x hx _ => (hPrimeT x (hST hx)).pos).trans hSmall
  have ht : 0 < t := Finset.prod_pos fun x hx => (hPrimeT x (hST (Finset.mem_of_mem_filter _ hx))).pos
  have hp := (hPrimeT p (hGT (Finset.mem_of_mem_filter _ hpV))).pos
  have hv := (hPrimeT v (hGT (Finset.mem_of_mem_filter _ hvV))).pos
  have hqG : q ∈ G := Finset.mem_of_mem_filter _ hqN
  have hqPrime := hPrimeT q (hGT hqG)
  have hq11 : Nat.Coprime 11 q := (Nat.coprime_primes (by decide) hqPrime).mpr (by
    have hqLarge := (Finset.mem_filter.mp hqG).2
    omega)
  have hSupplier := double_block_mixed_power_le_486
    hA hD hAShape hDShape hdCap ht hp hv hqPrime.pos hq11 hqDvd
  have hSum : (∑ x ∈ B, padicValNat 11 (x + 1)) =
      padicValNat 11 (u + 1) + (padicValNat 11 (p + 1) + padicValNat 11 (v + 1)) := by
    rw [hBPart, Finset.sum_union hUV, hU, Finset.sum_singleton, hV, Finset.sum_pair hpv]
  rw [← hSum] at hSupplier
  have hBudget := core45_mixed_supplier_budget_with_one_eleven_at_twenty
    h hS hm4 he4 hb hCore hCount hG hE hN hpB hqN hqDvd
  have hm := binary_le_8050_of_double_block_mixed_power hm4 hSupplier hBudget
  have hmCases := core45_binary_cases_of_le_8050_at_twenty h hS hm4 he4 hb hCore hCount hG hm
  exact core45_binary_link_in_double_sophie_block_at_twenty negative h hS hm4 he4 hb hCore hmCases
    hCount hG hB hN hpB hqN hqDvd hpD hd

#print axioms core45_binary_link_in_double_sophie_block_cases_at_twenty

end OMA.Erdos1052Z11SophieSourceBudget
