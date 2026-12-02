import Erdos1052Z11NineCleanSophieBlock
import Erdos1052Z11NineSophieSuppliedNotSingleton
import Erdos1052Z11NineSophieBinaryFactorCounts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourBinaryOppositeSuppliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open OMA.Erdos1052Z11NineCleanSophieBlock (core45_nine_clean_sophie_block_card)
open OMA.Erdos1052Z11NineSophieSuppliedNotSingleton (core45_nine_sophie_supplied_not_singleton)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- With four large binary factors and two suppliers of single terminal primes,
the suppliers lie in opposite Sophie blocks and both blocks have two factors. -/
theorem core45_nine_four_binary_opposite_suppliers {n b p q t v : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun x => x ∣ X)
    let C (x : ℕ) := G.filter (fun y => y ∣ x + 1)
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → 19646 ≤ m → p ∈ B → q ∈ B → p ≠ q →
      C p = {t} → C q = {v} → C t = ∅ → C v = ∅ →
      (∀ x ∈ B, x ≠ p → x ≠ q → C x = ∅) →
      ∃ sign : Bool, p ∈ (Q sign).primeFactors ∧ q ∈ (Q (!sign)).primeFactors ∧
        (Q sign).primeFactors.card = 2 ∧ (Q (!sign)).primeFactors.card = 2 := by
  intro P T G m X B C Q hCount hNine hFour hmLo hpB hqB hpq hpC hqC htC hvC hOther
  let u := m / 2
  change m % 4 = 2 at hm4
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hLo : 2503 ≤ u := by dsimp only [u]; omega
  have hProduct : (∏ x ∈ B, x) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimes (x : ℕ) (hx : x ∈ B) : x.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP (hBG hx))))
  obtain ⟨hBlocks, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product hOdd hLo
  obtain ⟨hDisjoint, hSum⟩ := normalized_sophie_prime_factor_partition hOdd hLo hPrimes hProduct
  have hQPos (sign : Bool) : 0 < Q sign := by
    cases sign
    · exact Nat.zero_lt_of_lt hMinus
    · exact Nat.zero_lt_of_lt hPlus
  have hMem {x : ℕ} (hx : x ∈ B) : ∃ sign, x ∈ (Q sign).primeFactors := by
    have hDvd : x ∣ plusBlock u * minusBlock u := by
      rw [hBlocks, ← hProduct]
      exact Finset.dvd_prod_of_mem id hx
    rcases (hPrimes x hx).dvd_mul.mp hDvd with hPlusDvd | hMinusDvd
    · exact ⟨true, Nat.mem_primeFactors.mpr ⟨hPrimes x hx, hPlusDvd, (hQPos true).ne'⟩⟩
    · exact ⟨false, Nat.mem_primeFactors.mpr ⟨hPrimes x hx, hMinusDvd, (hQPos false).ne'⟩⟩
  obtain ⟨sign, hpMem⟩ := hMem hpB
  have hSep : Disjoint (Q sign).primeFactors (Q (!sign)).primeFactors := by
    cases sign
    · exact hDisjoint.symm
    · exact hDisjoint
  have hTotal : (Q sign).primeFactors.card + (Q (!sign)).primeFactors.card = 4 := by
    rw [← hFour]
    cases sign
    · exact (Nat.add_comm _ _).trans hSum
    · exact hSum
  have hqSame : q ∉ (Q sign).primeFactors := by
    intro hqMem
    have hClean (x : ℕ) (hx : x ∈ B) (hxDvd : x ∣ Q (!sign)) (y : ℕ) (hy : y ∈ G) :
        ¬ y ∣ x + 1 := by
      have hxMem := Nat.mem_primeFactors.mpr ⟨hPrimes x hx, hxDvd, (hQPos (!sign)).ne'⟩
      have hxNeP : x ≠ p := fun hEq => Finset.disjoint_left.mp hSep hpMem (hEq ▸ hxMem)
      have hxNeQ : x ≠ q := fun hEq => Finset.disjoint_left.mp hSep hqMem (hEq ▸ hxMem)
      intro hyDvd
      have hyMem : y ∈ C x := Finset.mem_filter.mpr ⟨hy, hyDvd⟩
      rw [hOther x hx hxNeP hxNeQ] at hyMem
      exact Finset.notMem_empty _ hyMem
    have hCleanCount : 3 ≤ (Q (!sign)).primeFactors.card :=
      core45_nine_clean_sophie_block_card h hS hm4 he4 hb hCore (!sign)
        hCount hNine (show 8314 ≤ m by omega) hClean
    have hPair : ({p, q} : Finset ℕ) ⊆ (Q sign).primeFactors := by
      intro x hx
      rcases (show x = p ∨ x = q from by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx)
        with rfl | rfl
      · exact hpMem
      · exact hqMem
    have hCardPair : ({p, q} : Finset ℕ).card = 2 := Finset.card_eq_two.mpr ⟨p, q, hpq, rfl⟩
    have hLower := Finset.card_le_card hPair
    rw [hCardPair] at hLower
    omega
  have hqMem : q ∈ (Q (!sign)).primeFactors := by
    obtain ⟨qSign, hqFactor⟩ := hMem hqB
    have hCases : q ∈ (Q sign).primeFactors ∨ q ∈ (Q (!sign)).primeFactors := by
      cases qSign <;> cases sign
      · exact Or.inl hqFactor
      · exact Or.inr hqFactor
      · exact Or.inr hqFactor
      · exact Or.inl hqFactor
    exact hCases.resolve_left hqSame
  have hpNotOne : (Q sign).primeFactors.card ≠ 1 :=
    core45_nine_sophie_supplied_not_singleton h hS hm4 he4 hb hCore sign
      hCount hNine hmLo hpB hpMem hpC htC
  have hqNotOne : (Q (!sign)).primeFactors.card ≠ 1 :=
    core45_nine_sophie_supplied_not_singleton h hS hm4 he4 hb hCore (!sign)
      hCount hNine hmLo hqB hqMem hqC hvC
  have hpPositive : 0 < (Q sign).primeFactors.card := Finset.card_pos.mpr ⟨p, hpMem⟩
  have hqPositive : 0 < (Q (!sign)).primeFactors.card := Finset.card_pos.mpr ⟨q, hqMem⟩
  exact ⟨sign, hpMem, hqMem, by omega, by omega⟩

#print axioms core45_nine_four_binary_opposite_suppliers

end OMA.Erdos1052Z11NineFourBinaryOppositeSuppliers
