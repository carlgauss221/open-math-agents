import Erdos1052Z11NearEighteenTenSmall
import Erdos1052Z11NearMinimumSupport
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBinaryJointCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenTenSmall
  (core45_near_eighteen_effective_tail_cap core45_near_eighteen_large_and_small)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 15000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1000

private def oddFactors (p : ℕ) : Finset ℕ :=
  ((p + 1).primeFactors.erase 2).erase 11

private theorem mem_oddFactors {q p : ℕ} :
    q ∈ oddFactors p ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q ∣ p + 1 := by
  rw [oddFactors, Finset.mem_erase, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq11, hq2, hq, hd, _⟩
    exact ⟨hq, hq2, hq11, hd⟩
  · rintro ⟨hq, hq2, hq11, hd⟩
    exact ⟨hq11, hq2, hq, hd, Nat.succ_ne_zero p⟩

private theorem successor_factorization {p : ℕ}
    (hWeight : padicValNat 2 (p + 1) = 1)
    (hSquare : ∀ q ∈ oddFactors p, ¬ q * q ∣ p + 1) :
    p + 1 = 2 * 11 ^ padicValNat 11 (p + 1) * ∏ q ∈ oddFactors p, q := by
  let Q := oddFactors p
  have hTwo : 2 ∉ insert 11 Q := by
    intro h
    have hQ := (Finset.mem_insert.mp h).resolve_left (by decide : (2 : ℕ) ≠ 11)
    exact (mem_oddFactors.mp hQ).2.1 rfl
  have hEleven : 11 ∉ Q := fun h => (mem_oddFactors.mp h).2.2.1 rfl
  have hSupport : (p + 1).primeFactors ⊆ insert 2 (insert 11 Q) := by
    intro q hq
    by_cases hq2 : q = 2
    · exact Finset.mem_insert.mpr (Or.inl hq2)
    by_cases hq11 : q = 11
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hq11))
    obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (mem_oddFactors.mpr ⟨hqPrime, hq2, hq11, hqDvd⟩))
  have hOddPowers : (∏ q ∈ Q, q ^ (p + 1).factorization q) = ∏ q ∈ Q, q := by
    apply Finset.prod_congr rfl
    intro q hq
    obtain ⟨hPrime, _, _, hDvd⟩ := mem_oddFactors.mp hq
    have hLo := (hPrime.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hDvd
    have hHi : (p + 1).factorization q < 2 := by
      by_contra! hTooLarge
      have hD := (hPrime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hTooLarge
      exact hSquare q hq (by simpa only [pow_two] using hD)
    have hOne : (p + 1).factorization q = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hHi) hLo
    rw [hOne, pow_one]
  calc
    p + 1 = ∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q :=
      (Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero p)).symm
    _ = ∏ q ∈ insert 2 (insert 11 Q), q ^ (p + 1).factorization q := by
      apply Finset.prod_subset hSupport
      intro q _ hq
      rw [Finsupp.notMem_support_iff.mp (show q ∉ (p + 1).factorization.support by
        simpa only [Nat.support_factorization] using hq), pow_zero]
    _ = _ := by
      rw [Finset.prod_insert hTwo, Finset.prod_insert hEleven, hOddPowers,
        Nat.factorization_def _ Nat.prime_two, hWeight, pow_one,
        Nat.factorization_def _ (by decide : Nat.Prime 11), Nat.mul_assoc]

/-- When large binary seed factors supply no large nonseeds, their
successors share one bound for the product of the parts away from two and eleven. -/
theorem core45_near_binary_joint_cofactors {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) →
      ∃ a : ℕ → ℕ,
        (∀ p ∈ B, 0 < a p ∧ p + 1 = 2 * 11 ^ padicValNat 11 (p + 1) * a p) ∧
        (∏ p ∈ B, a p) ≤ 10 ^ 512 := by
  intro P T G m e B N hCount hNoSupply
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let F := availableFactors b c
  change m % 4 = 2 at hm4
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans hGP
  have hDP : D ⊆ P :=
    (core45_near_eighteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD hCount).1
  have hcHi : c ≤ (10 : ℕ) ^ 45 :=
    (by decide +kernel : ∀ z ∈ closePrimes, z ≤ 10 ^ 45) c hc
  have hGOut {p : ℕ} (hp : p ∈ G) : p ∉ D := by
    intro hpD
    rcases Finset.mem_insert.mp hpD with rfl | hpC
    · exact (Finset.mem_filter.mp hp).2.not_ge hcHi
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2 hpC
  obtain ⟨hMem, _, hUnique, hNoBinary, _, hNoSquare, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  obtain ⟨_, hFD, _, hCover, _⟩ := available_factors_data hb hc
  have hSupport (p : ℕ) (hp : p ∈ B) : oddFactors p ⊆ F ∪ S.erase c := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11, hqDvd⟩ := mem_oddFactors.mp hq
    have hqNo11 : q ∉ ({11} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hq11
    have hpP := hBP hp
    have hqP := hMem q hqPrime hq2 hqNo11 p hpP hqDvd
    by_cases hqD : q ∈ D
    · rcases hCover q hqD with rfl | rfl | hqFree | ⟨r, hrD, hrDvd⟩
      · exact (hNoBinary 5 hqPrime hq2 hqNo11 (five_dvd_binary_seed hm4) p hpP hqDvd).elim
      · exact (hNoEleven 61 hqPrime hq2 hqNo11
          (sixty_one_dvd_eleven_pow_add_one he4) p hpP hqDvd).elim
      · exact Finset.mem_union_left _ hqFree
      · have hEq := hUnique q hqPrime hq2 hqNo11 p hpP r (hDP hrD) hqDvd hrDvd
        exact (hGOut (Finset.mem_of_mem_filter _ hp) (hEq.symm ▸ hrD)).elim
    have hqT : q ∈ T := Finset.mem_sdiff.mpr
      ⟨hqP, fun hqC => hqD (Finset.mem_insert_of_mem hqC)⟩
    have hqc : q ≠ c := fun heq => hqD (heq.symm ▸ Finset.mem_insert_self c C)
    by_cases hqSmall : q ≤ (10 : ℕ) ^ 45
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨hqc, Finset.mem_filter.mpr ⟨hqT, hqSmall⟩⟩)
    have hqG : q ∈ G := Finset.mem_filter.mpr ⟨hqT, lt_of_not_ge hqSmall⟩
    have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG,
      fun hd => hNoBinary q hqPrime hq2 hqNo11 hd p hpP hqDvd,
      fun hd => hNoEleven q hqPrime hq2 hqNo11 hd p hpP hqDvd⟩
    exact (hNoSupply p hp q hqN hqDvd).elim
  let a (p : ℕ) := ∏ q ∈ oddFactors p, q
  have ha (p : ℕ) (hp : p ∈ B) :
      0 < a p ∧ p + 1 = 2 * 11 ^ padicValNat 11 (p + 1) * a p := by
    have hpP := hBP hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    have hpSeed := (Finset.mem_filter.mp hp).2.trans
      (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    have hpWeight := binary_weight_of_even_seed hpPrime hpTwo
      (show m % 2 = 0 by omega) hpSeed
    refine ⟨Finset.prod_pos (fun q hq => (mem_oddFactors.mp hq).1.pos),
      successor_factorization hpWeight ?_⟩
    intro q hq
    obtain ⟨hqPrime, hq2, hq11, _⟩ := mem_oddFactors.mp hq
    exact hNoSquare q hqPrime hq2 (by simpa only [Finset.mem_singleton] using hq11) p hpP
  have hPairwise : (B : Set ℕ).PairwiseDisjoint oddFactors := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro r hrp hrq
    obtain ⟨hrPrime, hr2, hr11, hrDvd⟩ := mem_oddFactors.mp hrp
    exact hpq (hUnique r hrPrime hr2 (by simpa only [Finset.mem_singleton] using hr11)
      p (hBP hp) q (hBP hq) hrDvd (mem_oddFactors.mp hrq).2.2.2)
  have hSub : B.biUnion oddFactors ⊆ F ∪ S.erase c := by
    intro q hq
    obtain ⟨p, hpB, hqp⟩ := Finset.mem_biUnion.mp hq
    exact hSupport p hpB hqp
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreePos (p : ℕ) (hp : p ∈ F) : 0 < p := (hP p (hDP (hFD hp))).1.pos
  have hDisjoint : Disjoint F (S.erase c) := Finset.disjoint_left.mpr fun p hpF hpS =>
    (Finset.mem_insert.mp (hFD hpF)).elim (Finset.ne_of_mem_erase hpS)
      ((Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hpS)).1).2)
  have hFProd : (∏ p ∈ F, p) ≤ (10 : ℕ) ^ 202 :=
    (by decide +kernel : ∀ x ∈ partners, ∀ z ∈ closePrimes,
      (∏ p ∈ availableFactors x z, p) ≤ (10 : ℕ) ^ 202) b hb c hc
  have hSProd : (∏ p ∈ S.erase c, p) ≤ (10 : ℕ) ^ 310 :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset _ _)
      (fun p hp _ => (hP p (hSP hp)).1.pos)).trans
      (core45_near_eighteen_large_and_small h hS hm4 he4 hb hCore hc hcD hCount).2.2.2.1
  refine ⟨a, ha, ?_⟩
  calc
    (∏ p ∈ B, a p) = ∏ q ∈ B.biUnion oddFactors, q := (Finset.prod_biUnion hPairwise).symm
    _ ≤ ∏ q ∈ F ∪ S.erase c, q :=
      Finset.prod_le_prod_of_subset_of_one_le' hSub (fun q hq _ =>
        (Finset.mem_union.mp hq).elim (hFreePos q)
          (fun hqS => (hP q (hSP (Finset.mem_of_mem_erase hqS))).1.pos))
    _ = (∏ q ∈ F, q) * ∏ q ∈ S.erase c, q := Finset.prod_union hDisjoint
    _ ≤ 10 ^ 202 * 10 ^ 310 := Nat.mul_le_mul hFProd hSProd
    _ = _ := (pow_add 10 202 310).symm

#print axioms core45_near_binary_joint_cofactors

end OMA.Erdos1052Z11NearBinaryJointCofactors
