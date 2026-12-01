import Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
import Erdos1052Z11Core45FourLargeAtTwentyBinarySplit
import Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FourLargeAtTwenty (core45_four_large_at_twenty)
open OMA.Erdos1052Z11Core45FourLargeAtTwentyExponents (core45_four_large_at_twenty_exponents)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty (core45_four_large_binary_successors_at_twenty)
open OMA.Erdos1052Z11Core45FourLargeAtTwentyBinarySplit
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge (core45_far_binary_successor_cofactors_without_large)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private free free_data from Erdos1052Z11Core45FarSieveData
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4000

/-- A block with one large factor has a correction divisible by the eleven
power in the large factor's successor. The correction cannot fit the checked residue. -/
private theorem no_single_large_factor {C x d A j k cap : ℕ}
    (hLo : 2 * (11 : ℕ) ^ (k - 1) * cap < C)
    (hClear : C % (11 : ℕ) ^ k + cap < 11 ^ k)
    (hd : 0 < d) (hA : 0 < A) (hCap : d * A ≤ cap)
    (hBlock : C = d * x) (hSucc : x + 1 = 2 * 11 ^ j * A) : False := by
  have hEq : C + d = 2 * 11 ^ j * (d * A) := calc
    _ = d * (x + 1) := by rw [hBlock, Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [hSucc]; ac_rfl
  have hHeavy : k ≤ j := by
    by_contra! hSmall
    have hBound : C + d ≤ 2 * (11 : ℕ) ^ (k - 1) * cap := by
      rw [hEq]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))) hCap
    exact (hBound.trans_lt hLo).not_ge (Nat.le_add_right _ _)
  have hdUpper : d ≤ cap := (Nat.le_mul_of_pos_right d hA).trans hCap
  let M : ℕ := 11 ^ k
  have hDvd : M ∣ C + d := by
    rw [hEq]
    exact (pow_dvd_pow 11 hHeavy).trans ((dvd_mul_left _ 2).trans (dvd_mul_right _ _))
  have hSum : C % M + d ≡ 0 [MOD M] :=
    ((Nat.mod_modEq C M).add_right d).trans (Nat.modEq_zero_iff_dvd.mpr hDvd)
  have hBelow : C % M + d < M := (Nat.add_le_add_left hdUpper (C % M)).trans_lt hClear
  have hZero := Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hSum)
  rw [Nat.mod_eq_of_lt hBelow] at hZero
  exact (Nat.add_pos_right _ hd).ne' hZero


/-- Disjoint supports bound the joint cofactor product of the two Sophie
blocks and their large factors' successors. If both blocks satisfy the residue
bounds at the square-root cap, one binary successor uses a large exterior. -/
theorem core45_two_large_binary_impossible_with_block_caps_at_twenty {n b cap : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let B := G.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    let C := sophieNormalizedBlock (padicValNat 2 n / 2)
    T.card ≤ 20 → 4 ≤ G.card → B.card = 2 → padicValNat 2 n / 2 ∈ nearEighteenBinaryHalfIndices →
      (∀ p ∈ B, ∀ q ∈ G, ¬ q ∣ p + 1) → 10 ^ 194 * (∏ p ∈ S, p) ≤ cap * cap →
      (∀ sign : Bool, ∃ k : ℕ,
        C sign % 11 ^ k + cap < 11 ^ k ∧ 2 * 11 ^ (k - 1) * cap < C sign) → False := by
  intro P T G S B C hCount hG hBCard hIndex hNoLarge hJoint hResidues
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let U (sign : Bool) := S.filter (fun p => p ∣ C sign)
  let F := free b ∪ S
  obtain ⟨hC, hUDisjoint, x, y, hx, hy, hxy, hCx, hCy⟩ :=
    core45_two_large_binary_at_twenty_split h hS hm4 he4 hb hCore hCount hG hBCard hIndex
  change C true * C false = X at hC
  change Disjoint (U true) (U false) at hUDisjoint
  change C true = (∏ p ∈ U true, p) * x at hCx
  change C false = (∏ p ∈ U false, p) * y at hCy
  obtain ⟨j, _, D, hDF, hxEq⟩ :=
    core45_far_binary_successor_cofactors_without_large h hS hm4 he4 hb hCore hNoLarge x hx
  obtain ⟨k, _, K, hKF, hyEq⟩ :=
    core45_far_binary_successor_cofactors_without_large h hS hm4 he4 hb hCore hNoLarge y hy
  change D ⊆ F at hDF
  change K ⊆ F at hKF
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, _⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeCore := (free_data b hb).1
  have hFP : F ⊆ P := Finset.union_subset (hFreeCore.trans hCP) hSP
  have hU (sign : Bool) : U sign ⊆ F := (Finset.filter_subset _ _).trans Finset.subset_union_right
  have hDivRaw (sign : Bool) : C sign ∣ 2 ^ m + 1 := by
    have hNorm : C sign ∣ X := by
      rw [← hC]
      cases sign
      · exact dvd_mul_left _ _
      · exact dvd_mul_right _ _
    exact hNorm.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hAgainst (sign : Bool) {p : ℕ} (hp : p ∈ B) {L : Finset ℕ} {u : ℕ}
      (hSucc : p + 1 = 2 * 11 ^ u * ∏ q ∈ L, q) : Disjoint (U sign) L := by
    refine Finset.disjoint_left.mpr ?_
    intro q hqU hqL
    have hqP := hFP (hU sign hqU)
    have hpP := hGP (Finset.mem_of_mem_filter _ hp)
    have hSeed := (Finset.mem_filter.mp hqU).2.trans (hDivRaw sign)
    have hSource : q ∣ p + 1 := by
      rw [hSucc]
      exact (Finset.dvd_prod_of_mem id hqL).mul_left _
    exact hNoBinary q (hP q hqP).1 (hP q hqP).2 (Finset.mem_filter.mp hqP).2 hSeed p hpP hSource
  have hDK : Disjoint D K := Finset.disjoint_left.mpr fun q hqD hqK => by
    have hqP := hFP (hDF hqD)
    have hqX : q ∣ x + 1 := by rw [hxEq]; exact (Finset.dvd_prod_of_mem id hqD).mul_left _
    have hqY : q ∣ y + 1 := by rw [hyEq]; exact (Finset.dvd_prod_of_mem id hqK).mul_left _
    exact hxy (hUnique q (hP q hqP).1 (hP q hqP).2 (Finset.mem_filter.mp hqP).2
      x (hGP (Finset.mem_of_mem_filter _ hx)) y (hGP (Finset.mem_of_mem_filter _ hy)) hqX hqY)
  let Fx := U true ∪ D
  let Fy := U false ∪ K
  have hxDisjoint : Disjoint (U true) D := hAgainst true hx hxEq
  have hyDisjoint : Disjoint (U false) K := hAgainst false hy hyEq
  have hDisjoint : Disjoint Fx Fy := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hUDisjoint, hAgainst true hy hyEq⟩,
      Finset.disjoint_union_right.mpr ⟨(hAgainst false hx hxEq).symm, hDK⟩⟩
  have hFDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun p hp hq =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2 (hFreeCore hp)
  have hFreeCap : (∏ p ∈ free b, p) ≤ 10 ^ 194 :=
    (by decide +kernel : ∀ a ∈ partners, (∏ p ∈ free a, p) ≤ 10 ^ 194) b hb
  have hBound : (∏ p ∈ Fx, p) * ∏ p ∈ Fy, p ≤ cap * cap := by
    rw [← Finset.prod_union hDisjoint]
    have hUnion : Fx ∪ Fy ⊆ F :=
      Finset.union_subset (Finset.union_subset (hU true) hDF) (Finset.union_subset (hU false) hKF)
    calc
      _ ≤ ∏ p ∈ F, p := Finset.prod_le_prod_of_subset_of_one_le' hUnion
        (fun p hp _ => (hP p (hFP hp)).1.pos)
      _ = (∏ p ∈ free b, p) * ∏ p ∈ S, p := Finset.prod_union hFDisjoint
      _ ≤ 10 ^ 194 * (∏ p ∈ S, p) := Nat.mul_le_mul_right _ hFreeCap
      _ ≤ cap * cap := hJoint
  have hReject (sign : Bool) {p j : ℕ} {L : Finset ℕ} (hLF : L ⊆ F)
      (hPart : Disjoint (U sign) L) (hLo : (∏ q ∈ U sign ∪ L, q) ≤ cap)
      (hShape : C sign = (∏ q ∈ U sign, q) * p)
      (hSucc : p + 1 = 2 * 11 ^ j * ∏ q ∈ L, q) : False := by
    have hSPos : 0 < ∏ q ∈ U sign, q := Finset.prod_pos fun q hq => (hP q (hFP (hU sign hq))).1.pos
    have hLPos : 0 < ∏ q ∈ L, q := Finset.prod_pos fun q hq => (hP q (hFP (hLF hq))).1.pos
    rw [Finset.prod_union hPart] at hLo
    obtain ⟨k, hClear, hSize⟩ := hResidues sign
    exact no_single_large_factor hSize hClear
      hSPos hLPos hLo hShape hSucc
  by_cases hxSmall : (∏ p ∈ Fx, p) ≤ cap
  · exact hReject true hDF hxDisjoint hxSmall hCx hxEq
  apply hReject false hKF hyDisjoint _ hCy hyEq
  by_contra! hyLarge
  have hyPos := (Nat.zero_le cap).trans_lt hyLarge
  have hBig : cap * cap < (∏ p ∈ Fx, p) * ∏ p ∈ Fy, p :=
    (Nat.mul_le_mul_left _ hyLarge.le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hxSmall) hyPos)
  exact hBig.not_ge hBound

theorem core45_four_large_impossible_with_block_caps_at_twenty {n b cap : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let C := sophieNormalizedBlock (padicValNat 2 n / 2)
    T.card ≤ 20 → G.card = 4 → 10 ^ 194 * (∏ p ∈ S, p) ≤ cap * cap →
      (∀ sign : Bool, ∃ k : ℕ,
        C sign % 11 ^ k + cap < 11 ^ k ∧ 2 * 11 ^ (k - 1) * cap < C sign) → False := by
  intro P T G S C hCount hG hJoint hResidues
  have hBCard := ((core45_four_large_at_twenty h hS hm4 he4 hb hCore hCount).2 hG).1
  have hIndex := (core45_four_large_at_twenty_exponents h hS hm4 he4 hb hCore hCount hG).2.2
  have hNoLarge := core45_four_large_binary_successors_at_twenty h hS hm4 he4 hb hCore hCount hG
  exact core45_two_large_binary_impossible_with_block_caps_at_twenty h hS hm4 he4 hb hCore
    hCount (show 4 ≤ G.card by omega) hBCard hIndex hNoLarge hJoint hResidues

#print axioms core45_two_large_binary_impossible_with_block_caps_at_twenty
#print axioms core45_four_large_impossible_with_block_caps_at_twenty

end OMA.Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
