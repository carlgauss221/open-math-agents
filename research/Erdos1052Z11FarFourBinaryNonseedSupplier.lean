import Erdos1052Z11FarFourBinarySupplierResidues
import Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11ExteriorSeedQuotients
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFourBinaryNonseedSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerBinaryCatalog (core45_far_lower_binary_catalog_and_bound)
open OMA.Erdos1052Z11FarFourBinarySupplierResidues
  (far_lower_binary_half_index_ge_2657 raw_sophie_pair_has_low_valuation
   one_small_of_low_binary_successor_pair raw_sophie_pair_small_partner_impossible raw_sophie_singleton_impossible)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
  (core45_far_binary_successor_products_without_large)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

/-- With four large binary prime factors and no small binary factor, a
binary prime supplies a large prime that divides neither seed. -/
theorem core45_far_four_binary_has_nonseed_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → B.card = 4 → (∀ q ∈ S, ¬ q ∣ X) →
      ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T S G m e X B N hCount hB hNoSmall
  let s := m / 2
  let Y := (1 + 11 ^ e) / 122
  have hIndex := (core45_far_lower_binary_catalog_and_bound h hS hm4 he4 hb hCore hAbsent hCount).1
  change s ∈ OMA.Erdos1052Z11FarLowerBinaryCatalog.farLowerBinaryHalfIndices at hIndex
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo := far_lower_binary_half_index_ge_2657 hIndex
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGP : G ⊆ P := hGT.trans Finset.sdiff_subset
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1

  by_contra hNone
  have hNoLarge (p : ℕ) (hp : p ∈ B) (q : ℕ) (hq : q ∈ G) : ¬ q ∣ p + 1 := by
    intro hDvd
    have hpP := hGP (Finset.mem_of_mem_filter _ hp)
    obtain ⟨hqPrime, hqTwo⟩ := hP q (hGP hq)
    have hqEleven := (Finset.mem_filter.mp (hGP hq)).2
    have hqNoBinary : ¬ q ∣ 2 ^ m + 1 := fun hRaw => hNoB q hqPrime hqTwo hqEleven hRaw p hpP hDvd
    have hqNoEleven : ¬ q ∣ 1 + 11 ^ e := fun hRaw => hNoE q hqPrime hqTwo hqEleven hRaw p hpP hDvd
    exact hNone ⟨p, hp, q, Finset.mem_filter.mpr ⟨hq, hqNoBinary, hqNoEleven⟩, hDvd⟩
  obtain ⟨hSingleBound, hPairBound⟩ := core45_far_binary_successor_products_without_large
    h hS hm4 he4 hb hCore hAbsent hCount hNoLarge

  obtain ⟨A, D, hSplit, hALo, hDLo, _, _, ⟨a, haHi, ha, hMinus⟩, ⟨d, hdHi, hd, hPlus⟩⟩ :=
    normalized_sophie_binary_blocks hsOdd (by omega : 2503 ≤ s)
  change sophieMinus s = a * A at hMinus
  change sophiePlus s = d * D at hPlus
  have hXEq : X = A * D := by simpa only [X, hmEq] using hSplit
  have hXT : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hA : A ∣ X := hXEq.symm ▸ dvd_mul_right A D
  have hD : D ∣ X := hXEq.symm ▸ dvd_mul_left D A
  have hCoprime : A.Coprime D := coprime_of_mul_dvd_prime_product hPrimeT (hXEq ▸ hXT)
  let QA := T.filter (fun p => p ∣ A)
  let QD := T.filter (fun p => p ∣ D)
  have hAProd : (∏ p ∈ QA, p) = A := prime_divisor_filter_product_eq hPrimeT (hA.trans hXT)
  have hDProd : (∏ p ∈ QD, p) = D := prime_divisor_filter_product_eq hPrimeT (hD.trans hXT)
  have hDisjoint : Disjoint QA QD := Finset.disjoint_left.mpr fun p hpA hpD => by
    have hBoth := Nat.dvd_gcd (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpD).2
    rw [hCoprime.gcd_eq_one] at hBoth
    exact (hPrimeT p (Finset.mem_of_mem_filter _ hpA)).not_dvd_one hBoth
  have hSub {Z : ℕ} (hZ : Z ∣ X) : T.filter (fun p => p ∣ Z) ⊆ B := by
    intro p hp
    obtain ⟨hpT, hpZ⟩ := Finset.mem_filter.mp hp
    have hpDvd := hpZ.trans hZ
    have hpG : p ∈ G := by
      refine Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge ?_⟩
      intro hpSmall
      exact hNoSmall p (Finset.mem_filter.mpr ⟨hpT, hpSmall⟩) hpDvd
    exact Finset.mem_filter.mpr ⟨hpG, hpDvd⟩
  have hPart : B = QA ∪ QD := by
    refine Finset.Subset.antisymm ?_ (Finset.union_subset (hSub hA) (hSub hD))
    intro p hp
    obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hp
    have hpT := hGT hpG
    change p ∣ X at hpX
    rw [hXEq] at hpX
    rcases (hPrimeT p hpT).dvd_mul.mp hpX with hpA | hpD
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, hpA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpT, hpD⟩)
  have hTotal := hB
  rw [hPart, Finset.card_union_of_disjoint hDisjoint] at hTotal
  have hOccupied {Z : ℕ} (J : Finset ℕ) (hProd : (∏ p ∈ J, p) = Z)
      (hLo : (2 : ℕ) ^ (s - 1) ≤ 5 * Z) : 0 < J.card := by
    by_contra! hEmpty
    have hJ : J = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hJ, Finset.prod_empty] at hProd
    rw [← hProd, Nat.mul_one] at hLo
    have hGap : (5 : ℕ) < 2 ^ (s - 1) := (by decide : (5 : ℕ) < 2 ^ 3).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact hGap.not_ge hLo
  have hAPos := hOccupied QA hAProd hALo
  have hDPos := hOccupied QD hDProd hDLo
  have hNoSingleton {Z F c : ℕ} (J : Finset ℕ) (hJB : J ⊆ B)
      (hSign : F = sophieMinus s ∨ F = sophiePlus s)
      (hc : 0 < c) (hcHi : c ≤ 5) (hF : F = c * Z)
      (hProd : (∏ p ∈ J, p) = Z) : J.card ≠ 1 := by
    intro hCard
    obtain ⟨p, hpSingle⟩ := Finset.card_eq_one.mp hCard
    have hpB := hJB (hpSingle.symm ▸ Finset.mem_singleton_self p)
    rw [hpSingle, Finset.prod_singleton] at hProd
    exact raw_sophie_singleton_impossible hIndex hSign hc hcHi
      (hF.trans (congrArg (fun t => c * t) hProd.symm)) (hSingleBound p hpB)
  have hACard : QA.card = 2 := by
    have hANo := hNoSingleton QA (hSub hA) (Or.inl rfl) ha haHi hMinus hAProd
    have hDNo := hNoSingleton QD (hSub hD) (Or.inr rfl) hd hdHi hPlus hDProd
    omega
  have hDCard : QD.card = 2 := by omega

  have hPick {Z F c : ℕ} (J : Finset ℕ) (hCard : J.card = 2)
      (hSign : F = sophieMinus s ∨ F = sophiePlus s)
      (hc : 0 < c) (hcHi : c ≤ 5) (hF : F = c * Z) (hProd : (∏ p ∈ J, p) = Z) :
      ∃ p ∈ J, ∃ u ∈ J, p ≠ u ∧ padicValNat 11 (p + 1) ≤ 3 ∧ F = c * p * u := by
    obtain ⟨p, u, hpu, hPair⟩ := Finset.card_eq_two.mp hCard
    have hp : p ∈ J := hPair.symm ▸ Finset.mem_insert_self _ _
    have hu : u ∈ J := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [hPair, Finset.prod_pair hpu] at hProd
    have hBlock : F = c * p * u := by rw [hF, ← hProd, Nat.mul_assoc]
    rcases raw_sophie_pair_has_low_valuation hIndex hSign hc hcHi hBlock with hpLow | huLow
    · exact ⟨p, hp, u, hu, hpu, hpLow, hBlock⟩
    · exact ⟨u, hu, p, hp, hpu.symm, huLow, hBlock.trans (by ac_rfl)⟩
  obtain ⟨p, hp, u, hu, hpu, hpLow, hMinusPair⟩ := hPick QA hACard (Or.inl rfl) ha haHi hMinus hAProd
  obtain ⟨q, hq, v, hv, hqv, hqLow, hPlusPair⟩ := hPick QD hDCard (Or.inr rfl) hd hdHi hPlus hDProd
  have hpq : p ≠ q := fun hEq => (Finset.disjoint_left.mp hDisjoint hp) (hEq.symm ▸ hq)
  have hpB := hSub hA hp
  have hqB := hSub hD hq
  rcases one_small_of_low_binary_successor_pair hpLow hqLow (hPairBound p hpB q hqB hpq) with hpSize | hqSize
  · exact raw_sophie_pair_small_partner_impossible hIndex (Or.inl rfl) ha haHi
      (hPrimeT p (Finset.mem_of_mem_filter _ hp)).pos hMinusPair hpLow hpSize
      (hPairBound p hpB u (hSub hA hu) hpu)
  · exact raw_sophie_pair_small_partner_impossible hIndex (Or.inr rfl) hd hdHi
      (hPrimeT q (Finset.mem_of_mem_filter _ hq)).pos hPlusPair hqLow hqSize
      (hPairBound q hqB v (hSub hD hv) hqv)

#print axioms core45_far_four_binary_has_nonseed_supplier

end OMA.Erdos1052Z11FarFourBinaryNonseedSupplier
