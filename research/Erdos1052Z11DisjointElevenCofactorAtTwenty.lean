import Erdos1052Z11Core45ElevenSuccessorShapeAtTwenty
import Erdos1052Z11ElevenCofactorCorrection
import Erdos1052Z11SmallElevenCofactor3100
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DisjointElevenCofactorAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenSuccessorShapeAtTwenty
  (core45_eleven_successor_shape_of_unique_large_divisor)
open OMA.Erdos1052Z11ElevenCofactorResidueBounds (elevenCofactorCorrection)
open OMA.Erdos1052Z11SmallElevenCofactor3100 (eleven_power_le_cofactor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4100

/-- A small eleven-seed factor already has its source in the seed. This
allows its product to share the bound for the odd part of the successor. -/
theorem core45_eleven_cofactor_correction_at_twenty {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun x => x ∣ Y)
    let J := S.filter (fun x => x ∣ Y)
    let s := ∏ x ∈ J, x
    r ∈ G → y ∈ E → r ∣ y + 1 → (∀ z ∈ G, z ∣ y + 1 → z = r) →
      122 * (s * y) = 1 + 11 ^ e → (∏ x ∈ S, x) ≤ 10 ^ 503 →
      ∃ k, y + 1 = r * k ∧ s * (k + 1) ≤ elevenCofactorCorrection s := by
  intro P T S G e Y E J s hrG hyE hrLink hOnly hScale hSCap
  obtain ⟨j, D, hD, hShape⟩ := core45_eleven_successor_shape_of_unique_large_divisor
    h hS hm4 he4 hb hCore hrG hyE hrLink hOnly
  change D ⊆ free b ∪ S at hD
  change y + 1 = 2 * 11 ^ j * r * ∏ x ∈ D, x at hShape
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hFree, _, _⟩ := free_data b hb
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFP : free b ∪ S ⊆ P := Finset.union_subset (hFree.trans hCP) hSP
  have hFDis : Disjoint (free b) S := Finset.disjoint_left.mpr fun z hzF hzS =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzS).1).2 (hFree hzF)
  have hyG : y ∈ G := (Finset.mem_filter.mp hyE).1
  have hyP : y ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyG).1).1
  have h122 : 122 ∣ 1 + 11 ^ e := ⟨s * y, hScale.symm⟩
  obtain ⟨_, _, _, _, _, _, _, hElevenOnce⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hDJ : Disjoint D J := Finset.disjoint_left.mpr fun z hzD hzJ => by
    obtain ⟨hzS, hzY⟩ := Finset.mem_filter.mp hzJ
    have hzP := hSP hzS
    have hzRaw : z ∣ 1 + 11 ^ e := hzY.trans (Nat.div_dvd_of_dvd h122)
    have hzLink : z ∣ y + 1 := by
      rw [hShape]
      exact (Finset.dvd_prod_of_mem id hzD).trans (dvd_mul_left _ _)
    exact hElevenOnce z (hP z hzP).1 (hP z hzP).2 (Finset.mem_filter.mp hzP).2
      hzRaw y hyP hzLink
  have hPos (z : ℕ) (hz : z ∈ free b ∪ S) : 0 < z := (hP z (hFP hz)).1.pos
  have hAllPos : 0 < ∏ z ∈ free b ∪ S, z := Finset.prod_pos hPos
  have hsPos : 0 < s := Finset.prod_pos fun z hz =>
    (hP z (hSP (Finset.mem_filter.mp hz).1)).1.pos
  have hSub : D ∪ J ⊆ free b ∪ S := Finset.union_subset hD
    ((Finset.filter_subset _ _).trans Finset.subset_union_right)
  have hProd := Nat.le_of_dvd hAllPos (Finset.prod_dvd_prod_of_subset _ _ id hSub)
  rw [Finset.prod_union hDJ, Finset.prod_union hFDis] at hProd
  have hFreeCap : (∏ x ∈ free b, x) ≤ 10 ^ 194 :=
    (by decide +kernel : ∀ b ∈ partners, (∏ x ∈ free b, x) ≤ 10 ^ 194) b hb
  have hDSCap : (∏ x ∈ D, x) * s ≤ 10 ^ 697 := calc
    _ ≤ (∏ x ∈ free b, x) * ∏ x ∈ S, x := hProd
    _ ≤ 10 ^ 194 * 10 ^ 503 := Nat.mul_le_mul hFreeCap hSCap
    _ = _ := (pow_add (10 : ℕ) 194 503).symm
  have hSmall : 122 * s + 1 < (11 : ℕ) ^ e := by
    have hyLo : 3 ≤ y := (by decide : (3 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
    have hThree : 122 * (s * 3) ≤ 1 + 11 ^ e := by
      rw [← hScale]
      exact Nat.mul_le_mul_left 122 (Nat.mul_le_mul_left s hyLo)
    omega
  have hjDiv : (11 : ℕ) ^ j ∣ y + 1 := by
    rw [hShape]
    exact (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hjCap := eleven_power_le_cofactor hScale hSmall hjDiv
  let d := ∏ x ∈ D, x
  let k := 2 * 11 ^ j * d
  refine ⟨k, hShape.trans (by dsimp only [k, d]; ac_rfl), ?_⟩
  calc
    s * (k + 1) = 2 * 11 ^ j * (d * s) + s := by dsimp only [k]; ring
    _ ≤ 2 * (122 * s + 1) * 10 ^ 697 + s :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hjCap) hDSCap) s

#print axioms core45_eleven_cofactor_correction_at_twenty

end OMA.Erdos1052Z11DisjointElevenCofactorAtTwenty
