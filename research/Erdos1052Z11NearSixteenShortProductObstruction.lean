import Erdos1052Z11NearSixteenElevenHalfIndexSieve
import Erdos1052Z11NearShortProductTail
import Erdos1052Z11NearShortProductWeightBounds
import Erdos1052Z11NearShortProductElevenBound
import Erdos1052Z11NearShortProductResidueCases
import Erdos1052Z11NearSixteenElevenSupplier
import Erdos1052Z11ElevenSupplierResidueBound
import Erdos1052Z11JointSuccessorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenShortProductObstruction

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (core45_near_sixteen_half_indices_mem nearSixteenElevenSurvivors)
open OMA.Erdos1052Z11NearSixteenLowHalfIndices
  (nearRefinedLowBinarySurvivors core45_near_sixteen_binary_le_5318)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11NearShortProductTail (core45_near_three_seed_tail_of_short_product)
open OMA.Erdos1052Z11NearShortProductWeightBounds
  (near_short_prefix_weight_bounds near_short_product_tail_eleven_weight_le_770)
open OMA.Erdos1052Z11NearShortProductElevenBound (near_short_product_eleven_supplier_lt_1815)
open OMA.Erdos1052Z11NearShortProductResidueCases (near_short_product_pair_residue_gt)
open OMA.Erdos1052Z11NearSixteenElevenSupplier (near_three_seed_tail_eleven_supplies_nonseed_of_binary_weight)
open OMA.Erdos1052Z11ElevenSupplierResidueBound (eleven_supplier_joint_residue_bound)
open OMA.Erdos1052Z11JointSuccessorProduct (joint_successor_product_le_of_bound)
open OMA.Erdos1052Z11NearSixteenElevenPrefix (core45_near_sixteen_eleven_prefix)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 6500

/-- A twelve-prime prefix below the known cutoff must have product above 10^768. -/
theorem core45_near_twelve_short_product_gt {n b c : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → U ⊆ T → U.card = 12 → (∀ p ∈ U, p < 10 ^ 535) →
      10 ^ 768 < ∏ p ∈ U, p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  change T.card ≤ 16 → U ⊆ T → _
  intro hCount hU hCard hSmall
  by_contra! hProd
  obtain ⟨hs, htMem⟩ := core45_near_sixteen_half_indices_mem h hS hm4 he4 hb hCore hc hcD hCount
  have hsLo : 2557 ≤ s :=
    (by decide +kernel : ∀ s ∈ nearRefinedLowBinarySurvivors, 2557 ≤ s) s hs
  have hmLo : 5114 ≤ m := by dsimp only [s] at hsLo; omega
  have hmHi : m ≤ 5318 := core45_near_sixteen_binary_le_5318 h hS hm4 he4 hb hCore hc hcD hCount
  have heLo : 838 ≤ e := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p := (hP p (Finset.mem_sdiff.mp (hU hp)).1).1.pos
  obtain ⟨hU2, hU11⟩ := near_short_prefix_weight_bounds hCard hUPos hProd
  obtain ⟨tail, hSame, hCofactors, hRWeight, hElevenWeight⟩ :=
    core45_near_three_seed_tail_of_short_product h hS hm4 he4 hb hCore hmLo heLo
      hCount hU hCard hSmall hU2 hU11 hProd
  let r := tail.nonseedPrime
  let y := tail.elevenPrime
  let d := tail.elevenCofactor
  let A := (1 + 11 ^ e) / 122
  let B := (2 : ℕ) ^ (m - 2945) * 11 ^ (e - 1590)
  let D := (2 : ℕ) ^ (m - 382) * 11 ^ (e - 850)
  let C := (2 : ℕ) ^ 12 * 10 ^ 768
  have hRep := near_short_product_tail_eleven_weight_le_770 tail hm4 hmLo hmHi heLo hCofactors
  have hPrefixProd : (∏ p ∈ tail.smallPrimes, p) ≤ 10 ^ 768 := by rwa [hSame]
  have hElevenExp : e - 850 ≤ e - (80 + (padicValNat 11 (tail.minusPrime + 1) +
      padicValNat 11 (tail.plusPrime + 1) + padicValNat 11 (tail.elevenPrime + 1))) := by omega
  have hD : D ≤ (r + 1) * C := by
    have hSize := joint_successor_product_le_of_bound tail.prefix_pos hPrefixProd
      tail.binary_weight_sum (hElevenExp.trans tail.eleven_weight_sum)
    rwa [tail.prefix_card] at hSize
  have hTwo : (2 : ℕ) ^ (m - 2945) ∣ r + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide) (Nat.succ_ne_zero _)).mpr hRWeight
  have hElevenLower : e - 1590 ≤ padicValNat 11 (r + 1) := by dsimp only [r]; omega
  have hEleven : (11 : ℕ) ^ (e - 1590) ∣ r + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide) (Nat.succ_ne_zero _)).mpr hElevenLower
  have hSupplierWeight : (2 : ℕ) ^ (s - 700) ∣ r + 1 :=
    (pow_dvd_pow 2 (by dsimp only [s]; omega : s - 700 ≤ m - 2945)).trans hTwo
  obtain ⟨hSupply, hrFloor⟩ := near_three_seed_tail_eleven_supplies_nonseed_of_binary_weight
    tail ((by decide : 2503 ≤ 2557).trans hsLo) hSupplierWeight
  have hCofactorPos := Nat.mul_pos (Nat.mul_pos tail.minus_cofactor_pos tail.plus_cofactor_pos)
    tail.eleven_cofactor_pos
  have hdCap : d ≤ 10 ^ 768 :=
    (Nat.le_of_dvd hCofactorPos (dvd_mul_left d (tail.minusCofactor * tail.plusCofactor))).trans hCofactors
  have heHi : e < 1815 := near_short_product_eleven_supplier_lt_1815 hmLo tail.nonseed_prime.pos
    tail.eleven_cofactor_pos hdCap tail.eleven_eq hD hEleven hSupply
  have htHi : t < 908 := by dsimp only [t]; omega
  have ht : t ∈ elevenSurvivors := by
    rcases Finset.mem_union.mp htMem with hOld | hNew
    · exact hOld
    · have hLower := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hNew).1).1).1
      omega
  have hB : B ∣ r + 1 := ((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd hTwo hEleven
  have hAEq : A = y * d := by
    dsimp only [A, e, y, d]
    rw [tail.eleven_eq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 122)]
  have hOdd (p : ℕ) (hp : p ∈ T \ tail.smallPrimes) : Odd p := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    exact (hP p hpP).1.odd_of_ne_two (hP p hpP).2
  have hrOdd : Odd r := hOdd r (by rw [tail.tail_eq]; simp [r])
  have hyOdd : Odd y := hOdd y (by rw [tail.tail_eq]; simp [y])
  obtain ⟨l, hSource⟩ := hSupply
  have hRequired : (2 * B - A % (2 * B)) * (2 * D - 3 * C) ≤ 3 * A * C := by
    rw [hAEq]
    exact eleven_supplier_joint_residue_bound tail.eleven_cofactor_pos hrFloor hSource hB hrOdd hyOdd hD
  have hmEq : 2 * (padicValNat 2 n / 2) = m := by dsimp only [m]; omega
  have heEq : 2 * (n.factorization 11 / 2) = e := by dsimp only [e]; omega
  have hObstruction := near_short_product_pair_residue_gt hs ht htHi
  dsimp only at hObstruction
  rw [hmEq, heEq] at hObstruction
  exact hObstruction.not_ge hRequired

/-- The eleven-prime prefix is separated from all the remaining exteriors. -/
theorem core45_near_eleven_prefix_with_large_tail {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 10 ^ 72) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1083 ∧ (∏ p ∈ U, p) ≤ 10 ^ 337 ∧
      ∀ p ∈ T \ U, 10 ^ 431 < p := by
  dsimp only
  intro hCount
  obtain ⟨U, hU, hCard, hSmall, hWeight, hProd⟩ :=
    core45_near_sixteen_eleven_prefix h hS hm4 he4 hb hCore hc hcD hCount
  refine ⟨U, hU, hCard, hSmall, hWeight, hProd, fun p hp => ?_⟩
  obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hp
  by_contra! hpCap
  have hCardV : (insert p U).card = 12 := by rw [Finset.card_insert_of_notMem hpU, hCard]
  have hSmallV (q : ℕ) (hq : q ∈ insert p U) : q < 10 ^ 535 := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hpCap.trans_lt (by decide +kernel)
    · exact (hSmall q hq).trans_le (by decide +kernel)
  have hLower := core45_near_twelve_short_product_gt h hS hm4 he4 hb hCore hc hcD
    hCount (Finset.insert_subset hpT hU) hCardV hSmallV
  have hUpper : (∏ q ∈ insert p U, q) ≤ 10 ^ 768 := by
    rw [Finset.prod_insert hpU, show (10 : ℕ) ^ 768 = 10 ^ 431 * 10 ^ 337 from pow_add 10 431 337]
    exact Nat.mul_le_mul hpCap hProd
  exact hLower.not_ge hUpper

#print axioms core45_near_twelve_short_product_gt
#print axioms core45_near_eleven_prefix_with_large_tail

end OMA.Erdos1052Z11NearSixteenShortProductObstruction
