import Erdos1052Z11NearEighteenSeedPartition
import Erdos1052Z11NearMinimumSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenSuccessorSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearEighteenTenSmall
  (core45_near_eighteen_effective_tail_cap core45_near_eighteen_large_and_small)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 15000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1000

/-- In the close profiles, if the normalized eleven seed has just one large
prime factor, its successor is twice a bounded cofactor times the product of
the large nonseeds that it supplies. -/
theorem core45_near_eleven_successor_support {n b c : ℕ}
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
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let R := N.filter (fun p => p ∣ Y + 1)
    T.card ≤ 18 → E.card = 1 →
      ∃ A : ℕ, 0 < A ∧ A ≤ 10 ^ 512 ∧ Y + 1 = 2 * A * ∏ p ∈ R, p := by
  intro P T G m e Y E N R hCount hE
  let C := coreWith2179742219647188991 b
  let D := insert c C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let F := availableFactors b c
  let V := (Y + 1) / 2
  change e % 4 = 2 at he4
  obtain ⟨_, _, _, _, hYProd, _⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change (∏ p ∈ E, p) = Y at hYProd
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hE
  have hyE : y ∈ E := hSingleton.symm ▸ Finset.mem_singleton_self y
  rw [hSingleton, Finset.prod_singleton] at hYProd
  have hYG : Y ∈ G := Finset.mem_of_mem_filter _ (hYProd ▸ hyE : Y ∈ E)
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hYP := hGP hYG
  have hDP : D ⊆ P :=
    (core45_near_eighteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD hCount).1
  have hYOut : Y ∉ D := by
    intro hYD
    rcases Finset.mem_insert.mp hYD with heq | hYC
    · have hcHi : c ≤ (10 : ℕ) ^ 45 :=
        (by decide +kernel : ∀ a ∈ closePrimes, a ≤ 10 ^ 45) c hc
      exact (Finset.mem_filter.mp hYG).2.not_ge (heq.symm ▸ hcHi)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hYG).1).2 hYC
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hYPrime, hYTwo⟩ := hP Y hYP
  obtain ⟨hMem, _, hUnique, hNoBinary, _, hNoSquare, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYSeed : Y ∣ (1 + 11 ^ e : ℕ) := hYRaw ▸ dvd_mul_left Y 122
  have hYWeight : padicValNat 2 (Y + 1) = 1 :=
    binary_weight_of_even_seed (a := 11) (j := e) hYPrime hYTwo (by omega)
      (by simpa only [Nat.add_comm] using hYSeed)
  have hYEven : 2 ∣ Y + 1 := by
    simpa only [hYWeight, pow_one] using
      (pow_padicValNat_dvd : (2 : ℕ) ^ padicValNat 2 (Y + 1) ∣ Y + 1)
  have hV : 2 * V = Y + 1 := Nat.mul_div_cancel' hYEven
  have hVPos : 0 < V := by omega
  have hVDvd : V ∣ Y + 1 := hV ▸ dvd_mul_left V 2
  have hVNoTwo : ¬ 2 ∣ V := by
    intro hd
    have hFour : (2 : ℕ) ^ 2 ∣ Y + 1 := by
      rw [← hV, pow_two]
      exact mul_dvd_mul_left 2 hd
    have hFact := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero Y)).mp hFour
    rw [Nat.factorization_def _ Nat.prime_two, hYWeight] at hFact
    omega
  have hVNoEleven : ¬ 11 ∣ V := by
    intro hd
    have hSum : 11 ∣ (11 : ℕ) ^ e + 123 := by
      have hScaled := (hd.trans hVDvd).mul_left 122
      rw [Nat.mul_add, Nat.mul_one, hYRaw] at hScaled
      rwa [show 1 + 11 ^ e + 122 = (11 : ℕ) ^ e + 123 by omega] at hScaled
    have hPow : 11 ∣ (11 : ℕ) ^ e := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ e by omega))
    exact (by decide : ¬ 11 ∣ (123 : ℕ)) ((Nat.dvd_add_iff_right hPow).mpr hSum)
  have hOther {p : ℕ} (hpV : p ∣ V) : p ≠ 2 ∧ p ∉ ({11} : Finset ℕ) := by
    refine ⟨fun heq => hVNoTwo (heq ▸ hpV), ?_⟩
    intro hm
    exact hVNoEleven ((Finset.mem_singleton.mp hm) ▸ hpV)
  have hSquare : Squarefree V := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    obtain ⟨hp2, hp11⟩ := hOther ((dvd_mul_right p p).trans hd)
    exact hNoSquare p hp hp2 hp11 Y hYP (hd.trans hVDvd)
  have hRF : R ⊆ V.primeFactors := by
    intro p hp
    obtain ⟨hpN, hpDvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpPrime, hp2⟩ := hP p (hGP (Finset.mem_of_mem_filter _ hpN))
    rw [← hV] at hpDvd
    have hpV := (hpPrime.dvd_mul.mp hpDvd).resolve_left fun hpTwo =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp hpTwo)
    exact Nat.mem_primeFactors.mpr ⟨hpPrime, hpV, hVPos.ne'⟩
  obtain ⟨_, hFD, _, hCover, _⟩ := available_factors_data hb hc
  let U := V.primeFactors \ R
  have hSupport : U ⊆ F ∪ S.erase c := by
    intro p hp
    obtain ⟨hpVF, hpNotR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpV, _⟩ := Nat.mem_primeFactors.mp hpVF
    obtain ⟨hp2, hp11⟩ := hOther hpV
    have hpSucc := hpV.trans hVDvd
    have hpP : p ∈ P := hMem p hpPrime hp2 hp11 Y hYP hpSucc
    by_cases hpD : p ∈ D
    · rcases hCover p hpD with rfl | rfl | hpAvail | ⟨q, hqD, hqDvd⟩
      · exact (hNoBinary 5 hpPrime hp2 hp11 (five_dvd_binary_seed hm4) Y hYP hpSucc).elim
      · have h61 : 61 ∣ (1 + 11 ^ e : ℕ) := (by decide : 61 ∣ 122).trans h122
        exact (hNoEleven 61 hpPrime hp2 hp11 h61 Y hYP hpSucc).elim
      · exact Finset.mem_union_left _ hpAvail
      · have hEq := hUnique p hpPrime hp2 hp11 Y hYP q (hDP hqD) hpSucc hqDvd
        exact (hYOut (hEq.symm ▸ hqD)).elim
    have hpT : p ∈ T := Finset.mem_sdiff.mpr
      ⟨hpP, fun hpC => hpD (Finset.mem_insert_of_mem hpC)⟩
    have hpc : p ≠ c := fun heq => hpD (heq.symm ▸ Finset.mem_insert_self c C)
    by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨hpc, Finset.mem_filter.mpr ⟨hpT, hpSmall⟩⟩)
    have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩
    have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpG,
      fun hd => hNoBinary p hpPrime hp2 hp11 hd Y hYP hpSucc,
      fun hd => hNoEleven p hpPrime hp2 hp11 hd Y hYP hpSucc⟩
    exact (hpNotR (Finset.mem_filter.mpr ⟨hpN, hpSucc⟩)).elim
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
  let A := ∏ p ∈ U, p
  have hA : A ≤ (10 : ℕ) ^ 512 := calc
    _ ≤ ∏ p ∈ F ∪ S.erase c, p :=
      Finset.prod_le_prod_of_subset_of_one_le' hSupport (fun p hp _ =>
        (Finset.mem_union.mp hp).elim (hFreePos p)
          (fun hpS => (hP p (hSP (Finset.mem_of_mem_erase hpS))).1.pos))
    _ = (∏ p ∈ F, p) * ∏ p ∈ S.erase c, p := Finset.prod_union hDisjoint
    _ ≤ 10 ^ 202 * 10 ^ 310 := Nat.mul_le_mul hFProd hSProd
    _ = _ := (pow_add 10 202 310).symm
  have hVProd : A * ∏ p ∈ R, p = V :=
    (Finset.prod_sdiff hRF).trans (Nat.prod_primeFactors_of_squarefree hSquare)
  refine ⟨A, Finset.prod_pos (fun p hp => ?_), hA, ?_⟩
  · exact (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1.pos
  · rw [mul_assoc, hVProd, hV]

#print axioms core45_near_eleven_successor_support

end OMA.Erdos1052Z11NearElevenSuccessorSupport
