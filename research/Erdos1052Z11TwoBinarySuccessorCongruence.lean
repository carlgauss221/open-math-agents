import Erdos1052Z11DoubleFoldedSuccessors
import Erdos1052Z11TwoLargeBinarySophieCofactors
import Erdos1052Z11LargeNonseedBinarySupplier
import Erdos1052Z11SophieResiduesModulo432
import Erdos1052Z11FiveLargeHalfIndexPairs
import Erdos1052Z11FiveLargeConditionalElevenCeilings
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoBinarySuccessorCongruence

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_small_product_bounds)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_small_exterior_product_le_442)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (farFiveLargeHalfIndexPairs nearFiveLargeHalfIndexPairs
   core45_far_five_large_half_index_pair_mem core45_near_five_large_half_index_pair_mem)
open OMA.Erdos1052Z11RefinedHalfIndexCatalogs
  (farBinaryHalfIndices7571 nearBinaryHalfIndices7851)
open OMA.Erdos1052Z11DoubleFoldedSuccessors (core45_large_successor_product_dvd_of_double_fold)
open OMA.Erdos1052Z11TwoLargeBinarySophieCofactors (core45_two_large_binary_sophie_cofactors)
open OMA.Erdos1052Z11SophieResiduesModulo432 (sophie_residue_obstruction_of_refined_index)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11LargeNonseedBinarySupplier
  (core45_nonseed_with_only_binary_suppliers_of_no_off_binary_product core45_off_binary_product_of_unique_nonseed)
open OMA.Erdos1052Z11FiveLargeConditionalElevenCeilings
  (core45_far_five_large_conditional_eleven_ceilings core45_near_five_large_conditional_eleven_ceilings)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (core45_five_large_support_distribution)
open private W from Erdos1052Z11Without240283
open private core45_den_le from Erdos1052Z11Core45ReducedDenominator
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 8500

private theorem factorization_seed_multiplier {K a b p : ℕ} (hK : K ≠ 0) :
    ((2 : ℕ) ^ a * 11 ^ b * K).factorization p =
      (if 2 = p then a else 0) + (if 11 = p then b else 0) + K.factorization p := by
  have h11 : Nat.Prime 11 := by decide
  have hPowTwo : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hPowEleven : (11 : ℕ) ^ b ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero hPowTwo hPowEleven) hK,
    Nat.factorization_mul hPowTwo hPowEleven, Nat.factorization_pow, Nat.factorization_pow,
    Nat.prime_two.factorization, h11.factorization]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- A divisor of a product of the two seed powers and an integer keeps
only its own powers of two and eleven when the other seed powers are discarded. -/
private theorem divisor_strip_seed_powers {z K m e a b : ℕ} (hz : 0 < z) (hK : 0 < K)
    (hD : z ∣ (2 : ℕ) ^ m * 11 ^ e * K)
    (hTwo : z.factorization 2 ≤ a) (hEleven : z.factorization 11 ≤ b) :
    z ∣ (2 : ℕ) ^ a * 11 ^ b * K := by
  apply (Nat.factorization_prime_le_iff_dvd hz.ne' (by positivity)).mp
  intro p hp
  rw [factorization_seed_multiplier hK.ne']
  by_cases hpTwo : p = 2
  · subst p
    simp only [show (11 : ℕ) ≠ 2 by decide, if_false, add_zero]
    exact hTwo.trans (Nat.le_add_right _ _)
  by_cases hpEleven : p = 11
  · subst p
    simp only [show (2 : ℕ) ≠ 11 by decide, if_false, zero_add]
    exact hEleven.trans (Nat.le_add_right _ _)
  have hOld := (Nat.factorization_prime_le_iff_dvd hz.ne' (by positivity)).mpr hD p hp
  rw [factorization_seed_multiplier hK.ne'] at hOld
  simpa only [Ne.symm hpTwo, Ne.symm hpEleven, if_false, zero_add] using hOld

private theorem successor_pair_dvd_of_small_valuations {u v m e K : ℕ} (hK : 0 < K)
    (hu2 : padicValNat 2 (u + 1) = 1) (hv2 : padicValNat 2 (v + 1) = 1)
    (hu11 : padicValNat 11 (u + 1) < 432) (hv11 : padicValNat 11 (v + 1) < 432)
    (hD : (u + 1) * (v + 1) ∣ 2 * 2 ^ m * 11 ^ e * K) :
    (u + 1) * (v + 1) ∣ 4 * 11 ^ 862 * K := by
  have hD' : (u + 1) * (v + 1) ∣ (2 : ℕ) ^ (m + 1) * 11 ^ e * K := by
    rw [pow_succ, Nat.mul_comm (2 ^ m) 2]
    exact hD
  change (u + 1) * (v + 1) ∣ (2 : ℕ) ^ 2 * 11 ^ 862 * K
  apply divisor_strip_seed_powers (a := 2) (b := 862) (by positivity) hK hD'
  · rw [Nat.factorization_mul (by omega : u + 1 ≠ 0) (by omega : v + 1 ≠ 0),
      Finsupp.add_apply, Nat.factorization_def _ Nat.prime_two,
      Nat.factorization_def _ Nat.prime_two, hu2, hv2]
  · rw [Nat.factorization_mul (by omega : u + 1 ≠ 0) (by omega : v + 1 ≠ 0),
      Finsupp.add_apply, Nat.factorization_def _ (by decide : Nat.Prime 11),
      Nat.factorization_def _ (by decide : Nat.Prime 11)]
    omega

private theorem no_off_binary_product_of_refined_index {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hs : padicValNat 2 n / 2 ∈ farBinaryHalfIndices7571 ∨
      padicValNat 2 n / 2 ∈ nearBinaryHalfIndices7851) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    (∏ p ∈ S, p) ≤ 10 ^ 442 → B.card = 2 →
      ¬ (∏ r ∈ N, r) ∣ ∏ p ∈ G \ B, (p + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun p => p ∣ X)
  let Q := T.filter (fun p => p ∣ X)
  let F := T.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let S₀ := S \ (Q ∪ F)
  let D := (∏ p ∈ C, W p).den
  let K := D * ∏ p ∈ S₀, p
  change (∏ p ∈ S, p) ≤ 10 ^ 442 → B.card = 2 →
    ¬ (∏ r ∈ N, r) ∣ ∏ p ∈ G \ B, (p + 1)
  intro hSmall hB hOff
  obtain ⟨hsLo, hResidue⟩ := sophie_residue_obstruction_of_refined_index hs
  have hmLo : 5114 ≤ m := by change 2557 ≤ m / 2 at hsLo; omega
  obtain ⟨u, v, du, dv, hBSet, huv, hdu, hduLe, hdv, hdvLe, hMinus, hPlus, hBinaryProd⟩ :=
    core45_two_large_binary_sophie_cofactors h hS hm4 he4 hb hCore hSmall hB
  change B = {u, v} at hBSet
  change sophieMinus s = u * du at hMinus
  change sophiePlus s = v * dv at hPlus
  change 2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * (u * v) at hBinaryProd
  have hFold : (∏ p ∈ B, (p + 1)) ∣ 2 * 2 ^ m * 11 ^ e * D * (∏ p ∈ S₀, p) :=
    core45_large_successor_product_dvd_of_double_fold (L := B)
      h hS hm4 he4 hb hCore (Finset.filter_subset _ _) hOff
  rw [hBSet, Finset.prod_pair huv, Nat.mul_assoc (2 * 2 ^ m * 11 ^ e) D] at hFold
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _ : S ⊆ T).trans Finset.sdiff_subset
  have hpPos (p : ℕ) (hp : p ∈ S) : 0 < p := (hP p (hSP hp)).1.pos
  have hK : 0 < K := Nat.mul_pos (Rat.den_pos _) (Finset.prod_pos fun p hp =>
    hpPos p (Finset.mem_sdiff.mp hp).1)
  have hD : D ≤ 10 ^ 194 := core45_den_le b hb
  have hBWeight (p : ℕ) (hp : p ∈ B) : padicValNat 2 (p + 1) = 1 := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp
      (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    have hpSeed : p ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    exact binary_weight_of_even_seed hpPrime hpTwo (by change m % 4 = 2 at hm4; omega) hpSeed
  have huB : u ∈ B := by rw [hBSet]; simp
  have hvB : v ∈ B := by rw [hBSet]; simp
  have hSmallProd : (∏ p ∈ S ∩ Q, p) * (∏ p ∈ S₀, p) ≤ 10 ^ 442 := by
    have hDisjoint : Disjoint (S ∩ Q) S₀ := Finset.disjoint_left.mpr fun p hp h0 =>
      (Finset.mem_sdiff.mp h0).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hp).2)
    have hSub : (S ∩ Q) ∪ S₀ ⊆ S := Finset.union_subset Finset.inter_subset_left Finset.sdiff_subset
    rw [← Finset.prod_union hDisjoint]
    exact (Finset.prod_le_prod_of_subset_of_one_le hSub (fun p _ => Nat.zero_le p)
      fun p hp _ => hpPos p hp).trans hSmall
  have hHigh : 432 ≤ padicValNat 11 (u + 1) ∨ 432 ≤ padicValNat 11 (v + 1) := by
    by_contra! hLow
    have hDiv := successor_pair_dvd_of_small_valuations hK
      (hBWeight u huB) (hBWeight v hvB) hLow.1 hLow.2 hFold
    have hLe := Nat.le_of_dvd (by positivity : 0 < 4 * 11 ^ 862 * K) hDiv
    have hBig : 2 ^ m + 1 ≤ 20 * 11 ^ 862 * (10 ^ 194 * 10 ^ 442) := calc
      _ = 5 * (∏ p ∈ S ∩ Q, p) * (u * v) := hBinaryProd
      _ ≤ 5 * (∏ p ∈ S ∩ Q, p) * ((u + 1) * (v + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ u) (Nat.le_succ v))
      _ ≤ 5 * (∏ p ∈ S ∩ Q, p) * (4 * 11 ^ 862 * K) := Nat.mul_le_mul_left _ hLe
      _ = 20 * 11 ^ 862 * (D * ((∏ p ∈ S ∩ Q, p) * (∏ p ∈ S₀, p))) := by
        dsimp only [K]
        rw [show (20 : ℕ) = 5 * 4 by decide]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hD hSmallProd)
    have hStrict : 20 * (11 : ℕ) ^ 862 * (10 ^ 194 * 10 ^ 442) < 2 ^ 5114 + 1 := by
      decide +kernel
    exact ((hBig.trans_lt hStrict).not_ge
      (Nat.add_le_add_right (Nat.pow_le_pow_right Nat.zero_lt_two hmLo) 1))
  have hCongruence {f p d : ℕ} (heq : f = p * d) (hVal : 432 ≤ padicValNat 11 (p + 1)) :
      11 ^ 432 ∣ f + d := by
    have hSum : f + d = (p + 1) * d := by rw [heq, Nat.add_mul, one_mul]
    rw [hSum]
    exact ((Nat.pow_dvd_pow 11 hVal).trans pow_padicValNat_dvd).trans (dvd_mul_right _ _)
  rcases hHigh with hu | hv
  · exact (hResidue du hdu hduLe).1 (hCongruence hMinus hu)
  · exact (hResidue dv hdv hdvLe).2 (hCongruence hPlus hv)

private theorem no_off_binary_product_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → B.card = 2 →
      ¬ (∏ r ∈ N, r) ∣ ∏ p ∈ G \ B, (p + 1) := by
  dsimp only
  intro hCount hG hB
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · have hPair := core45_far_five_large_half_index_pair_mem
      h hS hm4 he4 hb hCore hAbsent hCount hG
    rw [farFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
    obtain ⟨_, _, _, _, hSmall⟩ :=
      core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
    exact no_off_binary_product_of_refined_index h hS hm4 he4 hb hCore (Or.inl hPair.1.1)
      (hSmall.trans (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 10) (by decide : 421 ≤ 442))) hB
  · push Not at hAbsent
    obtain ⟨c, hc, hcD⟩ := hAbsent
    have hPair := core45_near_five_large_half_index_pair_mem
      h hS hm4 he4 hb hCore hc hcD hCount hG
    rw [nearFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
    have hSmall := core45_near_small_exterior_product_le_442 h hS hm4 he4 hb hCore hc hcD hCount
    exact no_off_binary_product_of_refined_index h hS hm4 he4 hb hCore (Or.inr hPair.1.1) hSmall hB

/-- With two large binary divisors, some nonseed prime has a binary supplier.
Every large simple supplier of that prime belongs to the binary support. -/
theorem core45_two_large_binary_forces_binary_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → B.card = 2 →
      ∃ r ∈ N, (∃ q ∈ B, r ∣ q + 1) ∧ ∀ q ∈ G, r ∣ q + 1 → q ∈ B := by
  dsimp only
  intro hCount hG hB
  exact core45_nonseed_with_only_binary_suppliers_of_no_off_binary_product h hS hb hCore
    (no_off_binary_product_at_eighteen h hS hm4 he4 hb hCore hCount hG hB)

/-- The pattern with two divisors from each seed and a single prime outside
both seeds is impossible. The other two patterns have a single large eleven
divisor, yielding the stated eleven valuation ceilings. -/
theorem core45_five_large_eleven_ceiling_after_sophie_congruence {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let V := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → G.card ≤ 5 →
      V.card = 1 ∧ e < 21034 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 20284) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let V := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
  change T.card ≤ 18 → G.card ≤ 5 →
    V.card = 1 ∧ n.factorization 11 < 21034 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → n.factorization 11 < 20284)
  intro hCount hG
  have hOne : V.card = 1 := by
    rcases core45_five_large_support_distribution h hS hm4 he4 hb hCore hCount hG with
      hTwo | hMiddle | hThree
    · exact hTwo.2.1
    · exact (no_off_binary_product_at_eighteen h hS hm4 he4 hb hCore hCount hG hMiddle.1
        (core45_off_binary_product_of_unique_nonseed h hS hm4 he4 hb hCore hCount hG hMiddle.2.2)).elim
    · exact hThree.2.1
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : n.factorization 11 < 20284 :=
    (core45_far_five_large_conditional_eleven_ceilings h hS hm4 he4 hb hCore hAbsent hCount hG).2.1 hOne.le
  refine ⟨hOne, ?_, hFar⟩
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · exact (hFar hAbsent).trans (by decide)
  · push Not at hAbsent
    obtain ⟨c, hc, hcD⟩ := hAbsent
    exact (core45_near_five_large_conditional_eleven_ceilings
      h hS hm4 he4 hb hCore hc hcD hCount hG).2.1 hOne.le

#print axioms core45_two_large_binary_forces_binary_supplier
#print axioms core45_five_large_eleven_ceiling_after_sophie_congruence

end OMA.Erdos1052Z11TwoBinarySuccessorCongruence
