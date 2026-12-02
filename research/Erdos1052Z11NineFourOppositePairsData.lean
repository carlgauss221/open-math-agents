import Erdos1052Z11NineFourBinaryOppositeSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourOppositePairsData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (divisor_prime_factors_of_prime_product)
open OMA.Erdos1052Z11NineFourBinaryOppositeSuppliers (core45_nine_four_binary_opposite_suppliers)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

private theorem companion_of_card_two {A : Finset ℕ} {p : ℕ}
    (hCard : A.card = 2) (hp : p ∈ A) : ∃ a ∈ A, p ≠ a ∧ A = {p, a} := by
  obtain ⟨r, s, hrs, hSet⟩ := Finset.card_eq_two.mp hCard
  have hpCases : p = r ∨ p = s := by
    simpa only [hSet, Finset.mem_insert, Finset.mem_singleton] using hp
  rcases hpCases with hpR | hpS
  · subst p
    exact ⟨s, hSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s), hrs, hSet⟩
  · subst p
    have hSwap : ({r, s} : Finset ℕ) = {s, r} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
    exact ⟨r, hSet.symm ▸ Finset.mem_insert_self r {s}, hrs.symm, hSet.trans hSwap⟩

/-- Each of the two opposite suppliers has a companion whose successor has no large divisor. -/
theorem core45_nine_four_opposite_pairs_data {n b p q t v : ℕ}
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
      ∃ (sign : Bool) (a d : ℕ), a ∈ B ∧ d ∈ B ∧ p ≠ a ∧ q ≠ d ∧
        (Q sign).primeFactors = {p, a} ∧ (Q (!sign)).primeFactors = {q, d} ∧
        C a = ∅ ∧ C d = ∅ ∧ Q sign = p * a ∧ Q (!sign) = q * d := by
  intro P T G m X B C Q hCount hNine hFour hmLo hpB hqB hpq hpC hqC htC hvC hOther
  obtain ⟨sign, hpMem, hqMem, hpCard, hqCard⟩ :=
    core45_nine_four_binary_opposite_suppliers h hS hm4 he4 hb hCore
      hCount hNine hFour hmLo hpB hqB hpq hpC hqC htC hvC hOther
  obtain ⟨a, haFactor, hpa, hPairP⟩ := companion_of_card_two hpCard hpMem
  obtain ⟨d, hdFactor, hqd, hPairQ⟩ := companion_of_card_two hqCard hqMem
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
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP (hBG hx))))
  have hBlocks := (normalized_sophie_blocks_large_product hOdd hLo).1
  have hDvd (s : Bool) : Q s ∣ ∏ x ∈ B, x := by
    rw [hProduct, ← hBlocks]
    cases s
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hData (s : Bool) :
      (Q s).primeFactors ⊆ B ∧ (∏ x ∈ (Q s).primeFactors, x) = Q s :=
    divisor_prime_factors_of_prime_product hPrimes (hDvd s)
  have hSep : Disjoint (Q sign).primeFactors (Q (!sign)).primeFactors := by
    have hDisjoint := (normalized_sophie_prime_factor_partition hOdd hLo hPrimes hProduct).1
    cases sign
    · exact hDisjoint.symm
    · exact hDisjoint
  have haq : a ≠ q := fun heq => Finset.disjoint_left.mp hSep (heq ▸ haFactor) hqMem
  have hdp : d ≠ p := fun heq => Finset.disjoint_left.mp hSep hpMem (heq ▸ hdFactor)
  obtain ⟨hSubP, hProdP⟩ := hData sign
  obtain ⟨hSubQ, hProdQ⟩ := hData (!sign)
  have haB : a ∈ B := hSubP haFactor
  have hdB : d ∈ B := hSubQ hdFactor
  have hProductP : Q sign = p * a := by rw [← hProdP, hPairP, Finset.prod_pair hpa]
  have hProductQ : Q (!sign) = q * d := by rw [← hProdQ, hPairQ, Finset.prod_pair hqd]
  exact ⟨sign, a, d, haB, hdB, hpa, hqd, hPairP, hPairQ,
    hOther a haB hpa.symm haq, hOther d hdB hdp hqd.symm, hProductP, hProductQ⟩

#print axioms core45_nine_four_opposite_pairs_data

end OMA.Erdos1052Z11NineFourOppositePairsData
