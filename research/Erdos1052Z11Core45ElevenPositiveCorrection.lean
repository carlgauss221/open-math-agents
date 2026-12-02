import Erdos1052Z11Core45ElevenSuccessorShapeAtTwenty
import Erdos1052Z11ElevenSeedPositiveCorrection
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ElevenPositiveCorrection

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenSuccessorShapeAtTwenty (core45_eleven_successor_shape_of_unique_large_divisor)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (eleven_seed_positive_correction_at_power_scale)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 3000

/-- If the single large eleven factor supplies exactly one large exterior,
its small seed factors and its small successor factors have disjoint supports. -/
theorem core45_eleven_seed_and_successor_cofactors {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let U := S.filter (fun p => p ∣ Y)
    r ∈ G → y ∈ E → E.card = 1 → r ∣ y + 1 → (∀ q ∈ G, q ∣ y + 1 → q = r) →
      ∃ j : ℕ, ∃ D : Finset ℕ, D ⊆ free b ∪ S ∧ Disjoint U D ∧
        122 * ((∏ q ∈ U, q) * y) = 1 + 11 ^ e ∧
        y + 1 = 2 * 11 ^ j * r * (∏ q ∈ D, q) := by
  intro P T S G e Y E U hrG hyE hE hrDvd hOnly
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let F := free b ∪ S
  obtain ⟨j, D, hDF, hSucc⟩ :=
    core45_eleven_successor_shape_of_unique_large_divisor h hS hm4 he4 hb hCore hrG hyE hrDvd hOnly
  change D ⊆ F at hDF
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans hTP
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans hTP
  have hyG := Finset.mem_of_mem_filter _ hyE
  have hyP := hGP hyG
  have hyU : y ∉ U := fun hy => (Finset.mem_filter.mp hyG).2.not_ge
    (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hy)).2
  have hYC : E = {y} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hyE) (by simp [hE])).symm
  have hYSupport : T.filter (fun q => q ∣ Y) = insert y U := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqT, hqY⟩ := Finset.mem_filter.mp hq
      rcases le_or_gt q (10 ^ 45) with hSmall | hLarge
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqT, hSmall⟩, hqY⟩)
      · have hqE : q ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqT, hLarge⟩, hqY⟩
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hYC ▸ hqE)))
    · intro hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hyG, (Finset.mem_filter.mp hyE).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hq),
          (Finset.mem_filter.mp hq).2⟩
  have hYDvd : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYProd := prime_divisor_filter_product_eq (fun p hp => (hP p (hTP hp)).1) hYDvd
  rw [hYSupport, Finset.prod_insert hyU, Nat.mul_comm y] at hYProd
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeed : 122 * ((∏ p ∈ U, p) * y) = 1 + 11 ^ e := by
    rw [hYProd]
    exact Nat.mul_div_cancel' h122
  have hFree := (free_data b hb).1
  have hFP : F ⊆ P := Finset.union_subset (hFree.trans hCP) hSP
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hUF : U ⊆ F := hUS.trans Finset.subset_union_right
  have hUD : Disjoint U D := by
    obtain ⟨_, _, _, _, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) hBalance
    apply Finset.disjoint_left.mpr
    intro q hqU hqD
    have hqP := hFP (hUF hqU)
    have hqSeed := (Finset.mem_filter.mp hqU).2.trans (Nat.div_dvd_of_dvd h122)
    have hqSource : q ∣ y + 1 := by
      rw [hSucc]
      exact (Finset.dvd_prod_of_mem id hqD).mul_left _
    exact hNoEleven q (hP q hqP).1 (hP q hqP).2 (Finset.mem_filter.mp hqP).2 hqSeed y hyP hqSource
  exact ⟨j, D, hDF, hUD, hSeed, hSucc⟩

private theorem positive_correction_with_joint_and_card_bounds {n b r y k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let U := S.filter (fun p => p ∣ Y)
    r ∈ G → y ∈ E → E.card = 1 → r ∣ y + 1 → (∀ q ∈ G, q ∣ y + 1 → q = r) →
      (∏ q ∈ S, q) ≤ 10 ^ k →
        ∃ c : ℕ, 0 < c ∧ c ≤ 10 ^ (199 + k + min k (45 * U.card)) ∧
          2 ^ padicValNat 2 (r + 1) ∣ 11 ^ e + c := by
  intro P T S G e Y E U hrG hyE hE hrDvd hOnly hProd
  let F := free b ∪ S
  obtain ⟨j, D, hDF, hUD, hSeed, hSucc⟩ :=
    core45_eleven_seed_and_successor_cofactors h hS hm4 he4 hb hCore hrG hyE hE hrDvd hOnly
  change D ⊆ F at hDF
  obtain ⟨hP, _, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans hTP
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans hTP
  have hyP := hGP (Finset.mem_of_mem_filter _ hyE)
  have hFree := (free_data b hb).1
  have hFP : F ⊆ P := Finset.union_subset (hFree.trans hCP) hSP
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hUF : U ⊆ F := hUS.trans Finset.subset_union_right
  have hUPos : 0 < ∏ q ∈ U, q := Finset.prod_pos fun p hp => (hP p (hFP (hUF hp))).1.pos
  have hFDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun q hqFree hqS =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqS).1).2 (hFree hqFree)
  have hFreeCap : (∏ p ∈ free b, p) ≤ 10 ^ 194 :=
    (by decide +kernel : ∀ b ∈ partners, (∏ p ∈ free b, p) ≤ 10 ^ 194) b hb
  have hUDCap : (∏ q ∈ U, q) * (∏ q ∈ D, q) ≤ 10 ^ (194 + k) := by
    rw [← Finset.prod_union hUD]
    calc
      _ ≤ ∏ q ∈ F, q := Finset.prod_le_prod_of_subset_of_one_le' (Finset.union_subset hUF hDF)
        (fun p hp _ => (hP p (hFP hp)).1.pos)
      _ = (∏ p ∈ free b, p) * (∏ p ∈ S, p) := Finset.prod_union hFDisjoint
      _ ≤ 10 ^ 194 * 10 ^ k := Nat.mul_le_mul hFreeCap hProd
      _ = _ := (pow_add (10 : ℕ) 194 k).symm
  have hUProd : (∏ q ∈ U, q) ≤ 10 ^ k :=
    (Finset.prod_le_prod_of_subset_of_one_le' hUS
      (fun p hp _ => (hP p (hSP hp)).1.pos)).trans hProd
  have hUCard : (∏ q ∈ U, q) ≤ 10 ^ (45 * U.card) := calc
    _ ≤ ∏ _q ∈ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun q hq => (Finset.mem_filter.mp (hUS hq)).2
    _ = _ := by rw [Finset.prod_const, ← pow_mul]
  have hUBound : (∏ q ∈ U, q) ≤ 10 ^ min k (45 * U.card) := by
    by_cases hSmall : k ≤ 45 * U.card
    · simpa only [min_eq_left hSmall] using hUProd
    · simpa only [min_eq_right (le_of_not_ge hSmall)] using hUCard
  obtain ⟨c, hc, hCap, hDvd⟩ := eleven_seed_positive_correction_at_power_scale
    (k := min k (45 * U.card)) (l := 194 + k)
    (hP y hyP).1.two_le hUPos hUBound hUDCap hSeed hSucc pow_padicValNat_dvd
  exact ⟨c, hc, by simpa only [show 194 + k + 5 = 199 + k by omega] using hCap, hDvd⟩

/-- If the single large eleven factor supplies exactly one large exterior,
the eleven power must have a bounded positive correction. -/
theorem core45_eleven_positive_correction_of_supplier {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let U := S.filter (fun p => p ∣ Y)
    r ∈ G → y ∈ E → E.card = 1 → r ∣ y + 1 → (∀ q ∈ G, q ∣ y + 1 → q = r) →
      (∏ q ∈ S, q) ≤ 10 ^ 548 →
        ∃ c : ℕ, 0 < c ∧ c ≤ 10 ^ (747 + 45 * U.card) ∧
          2 ^ padicValNat 2 (r + 1) ∣ 11 ^ e + c := by
  intro P T S G e Y E U hrG hyE hE hrDvd hOnly hProd
  obtain ⟨c, hc, hCap, hDvd⟩ := positive_correction_with_joint_and_card_bounds
    h hS hm4 he4 hb hCore hrG hyE hE hrDvd hOnly hProd
  have hExp : 199 + 548 + min 548 (45 * U.card) ≤ 747 + 45 * U.card := by
    have hMin := min_le_right 548 (45 * U.card)
    omega
  exact ⟨c, hc, hCap.trans (Nat.pow_le_pow_right (by decide) hExp), hDvd⟩

/-- A bound on the entire small product controls both factors in the
positive correction. -/
theorem core45_eleven_positive_correction_of_supplier_of_small_product {n b r y k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    r ∈ G → y ∈ E → E.card = 1 → r ∣ y + 1 → (∀ q ∈ G, q ∣ y + 1 → q = r) →
      (∏ q ∈ S, q) ≤ 10 ^ k →
        ∃ c : ℕ, 0 < c ∧ c ≤ 10 ^ (199 + 2 * k) ∧
          2 ^ padicValNat 2 (r + 1) ∣ 11 ^ e + c := by
  intro P T S G e Y E hrG hyE hE hrDvd hOnly hProd
  let U := S.filter (fun p => p ∣ Y)
  obtain ⟨c, hc, hCap, hDvd⟩ := positive_correction_with_joint_and_card_bounds
    h hS hm4 he4 hb hCore hrG hyE hE hrDvd hOnly hProd
  have hExp : 199 + k + min k (45 * U.card) ≤ 199 + 2 * k := by
    have hMin := min_le_left k (45 * U.card)
    omega
  exact ⟨c, hc, hCap.trans (Nat.pow_le_pow_right (by decide) hExp), hDvd⟩

#print axioms core45_eleven_seed_and_successor_cofactors
#print axioms core45_eleven_positive_correction_of_supplier
#print axioms core45_eleven_positive_correction_of_supplier_of_small_product

end OMA.Erdos1052Z11Core45ElevenPositiveCorrection
