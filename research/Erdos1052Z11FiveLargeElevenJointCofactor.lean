import Erdos1052Z11Core45FourLargeAtTwentyBinarySplit
import Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
import Erdos1052Z11NearFourLargeAtTwentyResidues
import Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeElevenJointCofactor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FourLargeAtTwentyBinarySplit (core45_two_large_binary_at_twenty_split)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
  (core45_binary_successor_cofactor_without_large)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11NearFourLargeAtTwentyResidues
  (near_four_large_at_twenty_residues_of_mem near_four_large_at_twenty_early_check
    near_four_large_at_twenty_400_product_bound)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private free free_data from Erdos1052Z11Core45FarSieveData
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private no_single_large_factor from Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

private theorem sophie_residues_at_joint_cap {s : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) (sign : Bool) :
    let C := sophieNormalizedBlock s sign
    ∃ k : ℕ, C % 11 ^ k + 3 * 10 ^ 399 < 11 ^ k ∧ 2 * 11 ^ (k - 1) * (3 * 10 ^ 399) < C := by
  by_cases hEarly : s = 2657 ∨ s = 2659
  · obtain ⟨k, _, hClear, hSize⟩ := near_four_large_at_twenty_early_check hEarly sign
    exact ⟨k, hClear, hSize⟩
  obtain ⟨hClear, _, hSize⟩ := near_four_large_at_twenty_residues_of_mem hs sign
  have hLarge : (2 : ℕ) ^ 2893 ≤ sophieNormalizedBlock s sign := by
    rcases hSize with h2657 | h2659 | hLarge
    · exact (hEarly (Or.inl h2657)).elim
    · exact (hEarly (Or.inr h2659)).elim
    · exact hLarge
  have hCap : (3 : ℕ) * 10 ^ 399 ≤ 10 ^ 400 := by decide +kernel
  refine ⟨395, (Nat.add_le_add_left hCap _).trans_lt hClear, ?_⟩
  exact ((Nat.mul_le_mul_left (2 * 11 ^ 394) hCap).trans_lt
    near_four_large_at_twenty_400_product_bound).trans_le hLarge

/-- The cofactor of an eleven supplier shares neither seed factors nor
successor factors with the isolated binary block. The binary residue
certificate forces that block to consume more than the complementary budget. -/
theorem core45_five_large_eleven_joint_cofactor_le_343 {n b p y : ℕ} {D_E : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let U_E := S.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 5 → B.card = 2 → m / 2 ∈ nearEighteenBinaryHalfIndices →
    p ∈ B → (∀ q ∈ G, ¬ q ∣ p + 1) → y ∈ E →
    (∏ q ∈ S, q) ≤ 10 ^ 548 → D_E ⊆ free b ∪ S →
    (∀ q ∈ D_E, q ∣ y + 1) → Disjoint D_E U_E →
    (∏ q ∈ U_E, q) * (∏ q ∈ D_E, q) ≤ 10 ^ 343 := by
  intro P T S G m e X Y B E U_E hCount hG hBCard hIndex hpB hpNoLarge hyE hSProd hDE hDEDiv hDEDisjoint
  let F := free b ∪ S
  let C := sophieNormalizedBlock (m / 2)
  let U (sign : Bool) := S.filter (fun q => q ∣ C sign)
  obtain ⟨hBlocks, _, x, z, hx, hz, hxz, hCx, hCz⟩ :=
    core45_two_large_binary_at_twenty_split h hS hm4 he4 hb hCore hCount
      (show 4 ≤ G.card by omega) hBCard hIndex
  change C true * C false = X at hBlocks
  change C true = (∏ q ∈ U true, q) * x at hCx
  change C false = (∏ q ∈ U false, q) * z at hCz
  have hPair : B = {x,z} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hz)) (by
      rw [hBCard, Finset.card_pair hxz])).symm
  have hSelected : ∃ sign : Bool, C sign = (∏ q ∈ U sign, q) * p := by
    rcases Finset.mem_insert.mp (hPair ▸ hpB) with heq | hpz
    · exact ⟨true, heq.symm ▸ hCx⟩
    · exact ⟨false, (Finset.mem_singleton.mp hpz).symm ▸ hCz⟩
  obtain ⟨sign, hBlock⟩ := hSelected
  let U_B := U sign
  obtain ⟨j, _, D_B, hDB, hpEq⟩ :=
    core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hpB hpNoLarge
  change D_B ⊆ F at hDB
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeCore := (free_data b hb).1
  have hFP : F ⊆ P := Finset.union_subset (hFreeCore.trans hCP) hSP
  have hpP : p ∈ P := hGP (Finset.mem_of_mem_filter _ hpB)
  have hyP : y ∈ P := hGP (Finset.mem_of_mem_filter _ hyE)
  have hUB : U_B ⊆ F := (Finset.filter_subset _ _).trans Finset.subset_union_right
  have hUE : U_E ⊆ F := (Finset.filter_subset _ _).trans Finset.subset_union_right
  have hCSeed : C sign ∣ X := by
    rw [← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hUBDvd (q : ℕ) (hq : q ∈ U_B) : q ∣ X := (Finset.mem_filter.mp hq).2.trans hCSeed
  have hUEDvd (q : ℕ) (hq : q ∈ U_E) : q ∣ Y := (Finset.mem_filter.mp hq).2
  have hDBDiv (q : ℕ) (hq : q ∈ D_B) : q ∣ p + 1 := by
    rw [hpEq]
    exact (Finset.dvd_prod_of_mem id hq).mul_left _
  have hXRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYRaw : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hNoBoth {q : ℕ} (hqP : q ∈ P) (hqX : q ∣ X) (hqY : q ∣ Y) : False :=
    ((hP q hqP).1.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hqX)) hqY
  have hpy : p ≠ y := by
    rintro rfl
    exact hNoBoth hpP (Finset.mem_filter.mp hpB).2 (Finset.mem_filter.mp hyE).2
  have hAvoidSeed {q u : ℕ} (hqP : q ∈ P) (huP : u ∈ P) (hqSeed : q ∣ X ∨ q ∣ Y) :
      ¬ q ∣ u + 1 := by
    obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
    have hqEleven := (Finset.mem_filter.mp hqP).2
    rcases hqSeed with hqX | hqY
    · exact hNoBinary q hqPrime hqTwo hqEleven (hqX.trans hXRaw) u huP
    · exact hNoEleven q hqPrime hqTwo hqEleven (hqY.trans hYRaw) u huP
  have hUBDB : Disjoint U_B D_B := Finset.disjoint_left.mpr fun q hqU hqD =>
    hAvoidSeed (hFP (hUB hqU)) hpP (Or.inl (hUBDvd q hqU)) (hDBDiv q hqD)
  by_contra! hTooBig
  have hBinaryLarge : 3 * 10 ^ 399 < (∏ q ∈ U_B, q) * (∏ q ∈ D_B, q) := by
    by_contra! hCap
    obtain ⟨k, hClear, hSize⟩ := sophie_residues_at_joint_cap hIndex sign
    exact no_single_large_factor hSize hClear
      (Finset.prod_pos fun q hq => (hP q (hFP (hUB hq))).1.pos)
      (Finset.prod_pos fun q hq => (hP q (hFP (hDB hq))).1.pos) hCap hBlock hpEq
  have hUBUE : Disjoint U_B U_E := Finset.disjoint_left.mpr fun q hqB hqE =>
    hNoBoth (hFP (hUB hqB)) (hUBDvd q hqB) (hUEDvd q hqE)
  have hUBDE : Disjoint U_B D_E := Finset.disjoint_left.mpr fun q hqU hqD =>
    hAvoidSeed (hFP (hUB hqU)) hyP (Or.inl (hUBDvd q hqU)) (hDEDiv q hqD)
  have hDBUE : Disjoint D_B U_E := Finset.disjoint_left.mpr fun q hqD hqU =>
    hAvoidSeed (hFP (hUE hqU)) hpP (Or.inr (hUEDvd q hqU)) (hDBDiv q hqD)
  have hDBDE : Disjoint D_B D_E := Finset.disjoint_left.mpr fun q hqB hqE => by
    have hqP := hFP (hDB hqB)
    exact hpy (hUnique q (hP q hqP).1 (hP q hqP).2 (Finset.mem_filter.mp hqP).2
      p hpP y hyP (hDBDiv q hqB) (hDEDiv q hqE))
  have hSupports : Disjoint (U_B ∪ D_B) (U_E ∪ D_E) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hUBUE, hUBDE⟩, Finset.disjoint_union_right.mpr ⟨hDBUE, hDBDE⟩⟩
  have hSupportSub : (U_B ∪ D_B) ∪ (U_E ∪ D_E) ⊆ F :=
    Finset.union_subset (Finset.union_subset hUB hDB) (Finset.union_subset hUE hDE)
  have hFreeDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun q hqFree hqS =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqS).1).2 (hFreeCore hqFree)
  have hFreeCap : (∏ q ∈ free b, q) ≤ 10 ^ 194 :=
    (by decide +kernel : ∀ a ∈ partners, (∏ q ∈ free a, q) ≤ 10 ^ 194) b hb
  have hJoint :
      ((∏ q ∈ U_B, q) * (∏ q ∈ D_B, q)) * ((∏ q ∈ U_E, q) * (∏ q ∈ D_E, q)) ≤ 10 ^ 742 := calc
    _ = ∏ q ∈ (U_B ∪ D_B) ∪ (U_E ∪ D_E), q := by
      rw [Finset.prod_union hSupports, Finset.prod_union hUBDB, Finset.prod_union hDEDisjoint.symm]
    _ ≤ ∏ q ∈ F, q := Finset.prod_le_prod_of_subset_of_one_le' hSupportSub
      (fun q hq _ => (hP q (hFP hq)).1.pos)
    _ = (∏ q ∈ free b, q) * ∏ q ∈ S, q := Finset.prod_union hFreeDisjoint
    _ ≤ 10 ^ 194 * 10 ^ 548 := Nat.mul_le_mul hFreeCap hSProd
    _ = _ := (pow_add (10 : ℕ) 194 548).symm
  have hContradiction := (by decide +kernel : (10 : ℕ) ^ 742 ≤ (3 * 10 ^ 399) * 10 ^ 343).trans_lt
    ((Nat.mul_lt_mul_of_pos_right hBinaryLarge (by decide : 0 < (10 : ℕ) ^ 343)).trans_le
      (Nat.mul_le_mul_left _ hTooBig.le))
  exact hContradiction.not_ge hJoint

#print axioms core45_five_large_eleven_joint_cofactor_le_343

end OMA.Erdos1052Z11FiveLargeElevenJointCofactor
