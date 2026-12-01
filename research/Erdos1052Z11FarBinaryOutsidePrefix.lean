import Erdos1052Z11FarBothBinarySeedSuppliers
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11SeedSuccessorShapeBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarBinaryOutsidePrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarBothBinarySeedSuppliers (core45_far_binary_successor_weight_le_69)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 5000

/-- A sufficiently large binary seed divisor has a successor factor outside
both seed supports and outside the given bounded prefix of large exteriors. -/
theorem core45_far_binary_successor_divisor_outside_prefix_of_floor {n b p : ℕ} {U : Finset ℕ}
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
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∏ q ∈ K, q) ≤ 10 ^ 68 → B.card = 2 → p ∈ B →
      2 * 11 ^ 69 * 10 ^ 3852 < p → U ⊆ G → (∏ q ∈ U, q) ≤ 10 ^ 3374 →
      ∃ q ∈ N \ U, q ∣ p + 1 := by
  intro P T S G m e B N K hCount hK hB hp hpBig hU hUProd
  let V := S ∪ (U ∩ N)
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hUT : U ⊆ T := hU.trans hGT
  have hGP : G ⊆ P := hGT.trans Finset.sdiff_subset
  obtain ⟨hpG, hpDiv⟩ := Finset.mem_filter.mp hp
  have hpP := hGP hpG
  have hpRaw : p ∣ 2 ^ m + 1 :=
    hpDiv.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hVT : V ⊆ T :=
    Finset.union_subset hST (Finset.inter_subset_left.trans hUT)
  have hpOut : p ∉ V := by
    intro hpV
    rcases Finset.mem_union.mp hpV with hpS | hpUN
    · exact (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hpUN).2).2.1 hpRaw
  have hDisjoint : Disjoint S (U ∩ N) := Finset.disjoint_left.mpr fun q hqS hqUN =>
    (Finset.mem_filter.mp (hU (Finset.mem_inter.mp hqUN).1)).2.not_ge
      (Finset.mem_filter.mp hqS).2
  have hSProd : (∏ q ∈ S, q) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hUNProd : (∏ q ∈ U ∩ N, q) ≤ 10 ^ 3374 :=
    (Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_left
      (fun q hq _ => (hP q (hGP (hU hq))).1.pos)).trans hUProd
  have hVProd : (∏ q ∈ V, q) ≤ 10 ^ 284 * 10 ^ 3374 := by
    dsimp only [V]
    rw [Finset.prod_union hDisjoint]
    exact Nat.mul_le_mul hSProd hUNProd
  by_contra hNone
  have hFactor (q : ℕ) (hqT : q ∈ T) (hqDiv : q ∣ p + 1) : q ∈ V := by
    by_cases hqSmall : q ≤ 10 ^ 45
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, hqSmall⟩)
    · have hqG : q ∈ G := Finset.mem_filter.mpr ⟨hqT, lt_of_not_ge hqSmall⟩
      have hqP := hGP hqG
      obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
      have hqEleven := (Finset.mem_filter.mp hqP).2
      have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG,
        fun hDiv => hNoB q hqPrime hqTwo hqEleven hDiv p hpP hqDiv,
        fun hDiv => hNoE q hqPrime hqTwo hqEleven hDiv p hpP hqDiv⟩
      have hqU : q ∈ U := by
        by_contra hqOut
        exact hNone ⟨q, Finset.mem_sdiff.mpr ⟨hqN, hqOut⟩, hqDiv⟩
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hqU, hqN⟩)
  obtain ⟨j, hjDvd, hBound⟩ := core45_seed_successor_shape_bound
    h hS hm4 he4 hb hCore (hGT hpG) (Or.inl hpRaw) hVT hpOut hFactor
  have hpWeight := core45_far_binary_successor_weight_le_69
    h hS hm4 he4 hb hCore hAbsent hCount hK hB p hp
  have hj : j ≤ 69 :=
    ((padicValNat_dvd_iff_le_of_ne_one (by decide : (11 : ℕ) ≠ 1)
      (Nat.succ_ne_zero p)).mp hjDvd).trans hpWeight
  have hUpper : p + 1 ≤ 2 * 11 ^ 69 * (10 ^ 194 * (10 ^ 284 * 10 ^ 3374)) :=
    hBound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))
      (Nat.mul_le_mul_left _ hVProd))
  have hScale : (10 : ℕ) ^ 194 * (10 ^ 284 * 10 ^ 3374) = 10 ^ 3852 := by
    rw [← pow_add (10 : ℕ) 284 3374, ← pow_add (10 : ℕ) 194 (284 + 3374)]
  rw [hScale] at hUpper
  exact hpBig.not_ge ((Nat.le_succ p).trans hUpper)

/-- The coarser size cutoff also forces a successor factor outside the prefix. -/
theorem core45_far_binary_successor_divisor_outside_prefix {n b p : ℕ} {U : Finset ℕ}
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
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∏ q ∈ K, q) ≤ 10 ^ 68 → B.card = 2 → p ∈ B →
      10 ^ 4000 < p → U ⊆ G → (∏ q ∈ U, q) ≤ 10 ^ 3374 →
      ∃ q ∈ N \ U, q ∣ p + 1 := by
  intro P T S G m e B N K hCount hK hB hp hpBig hU hUProd
  have hStrict : (2 : ℕ) * 11 ^ 69 * 10 ^ 3852 < 10 ^ 4000 := by decide +kernel
  exact core45_far_binary_successor_divisor_outside_prefix_of_floor
    h hS hm4 he4 hb hCore hAbsent hCount hK hB hp (hStrict.trans hpBig) hU hUProd

#print axioms core45_far_binary_successor_divisor_outside_prefix_of_floor
#print axioms core45_far_binary_successor_divisor_outside_prefix

end OMA.Erdos1052Z11FarBinaryOutsidePrefix
