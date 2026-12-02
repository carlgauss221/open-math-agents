import Erdos1052Z11NineSophieCompanionCofactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineCleanSophieTripleCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private exact_eleven_weight from Erdos1052Z11NineSophieCompanionCofactors

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000

/-- Three distinct binary factors without large primes in their successors
share one cofactor budget after removing the exact powers of two and eleven. -/
theorem core45_nine_clean_sophie_triple_cofactors {n b a₁ a₂ a₃ : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let C (v : ℕ) := G.filter (fun p => p ∣ v + 1)
    T.card ≤ 20 → G.card = 9 → a₁ ∈ B → a₂ ∈ B → a₃ ∈ B →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → C a₁ = ∅ → C a₂ = ∅ → C a₃ = ∅ →
      ∃ F₁ F₂ F₃ : ℕ, 0 < F₁ ∧ 0 < F₂ ∧ 0 < F₃ ∧ F₁ * F₂ * F₃ ≤ 10 ^ 508 ∧
        a₁ + 1 = 2 * 11 ^ (padicValNat 11 (a₁ + 1)) * F₁ ∧
        a₂ + 1 = 2 * 11 ^ (padicValNat 11 (a₂ + 1)) * F₂ ∧
        a₃ + 1 = 2 * 11 ^ (padicValNat 11 (a₃ + 1)) * F₃ := by
  intro P T G m X B C hCount hNine haB hbB hcB hAB hAC hBC haEmpty hbEmpty hcEmpty
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let I : Finset ℕ := {a₁, a₂, a₃}
  change m % 4 = 2 at hm4
  have hmEven : m % 2 = 0 := by omega
  obtain ⟨hP, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hIB : I ⊆ B := by
    intro p hp
    rcases (show p = a₁ ∨ p = a₂ ∨ p = a₃ from by
      simpa only [I, Finset.mem_insert, Finset.mem_singleton] using hp) with rfl | rfl | rfl
    · exact haB
    · exact hbB
    · exact hcB
  have haI : a₁ ∈ I := by simp [I]
  have hbI : a₂ ∈ I := by simp [I]
  have hcI : a₃ ∈ I := by simp [I]
  obtain ⟨j, U, hEach, hCap⟩ :=
    core45_nine_joint_successor_support h hS hm4 he4 hb hCore hCount hNine (hIB.trans hBG)
  have hOrdinary {v p : ℕ} (hvI : v ∈ I) (hpU : p ∈ U v) : p ∈ P :=
    hFreeSmall ((hEach v hvI).1 hpU)
  have hPositive {v : ℕ} (hvI : v ∈ I) : 0 < ∏ p ∈ U v, p :=
    Finset.prod_pos fun p hp => (hP p (hOrdinary hvI hp)).1.pos
  have hShape {v : ℕ} (hvI : v ∈ I) (hEmpty : C v = ∅) :
      v + 1 = 2 * 11 ^ (padicValNat 11 (v + 1)) * ∏ p ∈ U v, p := by
    have hvB : v ∈ B := hIB hvI
    obtain ⟨hvPrime, hvTwo⟩ := hP v (hGP (hBG hvB))
    have hvSeed : v ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hvB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    have hvWeight := binary_weight_of_even_seed hvPrime hvTwo hmEven hvSeed
    have hV := (hEach v hvI).2.2
    change v + 1 = 2 ^ (padicValNat 2 (v + 1)) * 11 ^ (j v) * (∏ p ∈ U v, p) *
      ∏ p ∈ C v, p at hV
    rw [hvWeight, pow_one, hEmpty, Finset.prod_empty, mul_one] at hV
    have hNoEleven : ¬ 11 ∣ ∏ p ∈ U v, p := by
      have hPrime : Nat.Prime 11 := by decide
      apply hPrime.prime.not_dvd_finsetProd
      intro p hp hd
      have hpP := hOrdinary hvI hp
      have hEq := (Nat.prime_dvd_prime_iff_eq hPrime (hP p hpP).1).mp hd
      exact (Finset.mem_filter.mp hpP).2 (Finset.mem_singleton.mpr hEq.symm)
    have hExact : padicValNat 11 (v + 1) = j v :=
      exact_eleven_weight (a := 1) (L := 1) (by simpa only [pow_one, mul_one] using hV)
        hNoEleven (by decide)
    rw [hExact]
    exact hV
  refine ⟨∏ p ∈ U a₁, p, ∏ p ∈ U a₂, p, ∏ p ∈ U a₃, p,
    hPositive haI, hPositive hbI, hPositive hcI, ?_,
    hShape haI haEmpty, hShape hbI hbEmpty, hShape hcI hcEmpty⟩
  have haOut : a₁ ∉ ({a₂, a₃} : Finset ℕ) := by simp [hAB, hAC]
  have hbOut : a₂ ∉ ({a₃} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hBC
  simpa only [I, Finset.prod_insert haOut, Finset.prod_insert hbOut, Finset.prod_singleton,
    Nat.mul_assoc] using hCap

#print axioms core45_nine_clean_sophie_triple_cofactors

end OMA.Erdos1052Z11NineCleanSophieTripleCofactors
