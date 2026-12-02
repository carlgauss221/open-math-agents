import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieCompanionCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000

private theorem exact_eleven_weight {x a j D L : ℕ}
    (hShape : x + 1 = 2 ^ a * 11 ^ j * D * L) (hD : ¬ 11 ∣ D) (hL : ¬ 11 ∣ L) :
    padicValNat 11 (x + 1) = j := by
  have hPrime : Nat.Prime 11 := by decide
  let : Fact (Nat.Prime 11) := ⟨hPrime⟩
  let A : ℕ := 2 ^ a * D * L
  have hPow : ¬ 11 ∣ (2 : ℕ) ^ a := fun h =>
    (by decide : ¬ (11 : ℕ) ∣ 2) (hPrime.dvd_of_dvd_pow h)
  have hA : ¬ 11 ∣ A := fun h =>
    (hPrime.dvd_mul.mp h).elim (fun h' => (hPrime.dvd_mul.mp h').elim hPow hD) hL
  have hA0 : A ≠ 0 := fun hn => hA (hn.symm ▸ dvd_zero 11)
  have h110 : (11 : ℕ) ^ j ≠ 0 := (Nat.pow_pos (by decide : 0 < (11 : ℕ))).ne'
  have hEq : x + 1 = 11 ^ j * A := by rw [hShape]; dsimp only [A]; ac_rfl
  rw [hEq, padicValNat.mul h110 hA0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hA, add_zero]

/-- The binary supplier, its companion, and its supplied prime share one
ordinary cofactor product bound, with the exact successor valuations. -/
theorem core45_nine_sophie_companion_cofactors {n b p q t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun r => 10 ^ 45 < r)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun r => r ∣ X)
    let N := G.filter (fun r => ¬ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ 1 + 11 ^ e)
    let C (v : ℕ) := G.filter (fun r => r ∣ v + 1)
    T.card ≤ 20 → G.card = 9 → p ∈ B → q ∈ B → p ≠ q → t ∈ N →
      C p = {t} → C q = ∅ → C t = ∅ →
      ∃ D F J : ℕ, 0 < D ∧ 0 < F ∧ 0 < J ∧ D * F * J ≤ 10 ^ 508 ∧
        p + 1 = 2 * 11 ^ (padicValNat 11 (p + 1)) * D * t ∧
        q + 1 = 2 * 11 ^ (padicValNat 11 (q + 1)) * F ∧
        t + 1 = 2 ^ (padicValNat 2 (t + 1)) * 11 ^ (padicValNat 11 (t + 1)) * J := by
  intro P T G m e X B N C hCount hNine hpB hqB hpq htN hpC hqC htC
  let S := T.filter (fun r => r ≤ 10 ^ 45)
  let I : Finset ℕ := {p, q, t}
  change m % 4 = 2 at hm4
  have hmEven : m % 2 = 0 := by omega
  obtain ⟨hP, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hpG : p ∈ G := hBG hpB
  have hqG : q ∈ G := hBG hqB
  have htG : t ∈ G := Finset.mem_of_mem_filter _ htN
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hSeed {r : ℕ} (hrB : r ∈ B) : r ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hrB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hWeight {r : ℕ} (hrB : r ∈ B) : padicValNat 2 (r + 1) = 1 := by
    obtain ⟨hrPrime, hrTwo⟩ := hP r (hGP (hBG hrB))
    exact binary_weight_of_even_seed hrPrime hrTwo hmEven (hSeed hrB)
  have hNeT {r : ℕ} (hrB : r ∈ B) : r ≠ t := fun hEq =>
    (Finset.mem_filter.mp htN).2.1 (hEq ▸ hSeed hrB)
  have hI : I ⊆ G := by
    intro r hr
    rcases (show r = p ∨ r = q ∨ r = t from by
      simpa only [I, Finset.mem_insert, Finset.mem_singleton] using hr) with rfl | rfl | rfl
    · exact hpG
    · exact hqG
    · exact htG
  have hpI : p ∈ I := by simp [I]
  have hqI : q ∈ I := by simp [I]
  have htI : t ∈ I := by simp [I]
  obtain ⟨j, U, hEach, hCap⟩ :=
    core45_nine_joint_successor_support h hS hm4 he4 hb hCore hCount hNine hI
  let D := ∏ d ∈ U p, d
  let F := ∏ d ∈ U q, d
  let J := ∏ d ∈ U t, d
  have hpShape := (hEach p hpI).2.2
  have hqShape := (hEach q hqI).2.2
  have htShape := (hEach t htI).2.2
  change p + 1 = 2 ^ (padicValNat 2 (p + 1)) * 11 ^ (j p) * D * ∏ r ∈ C p, r at hpShape
  change q + 1 = 2 ^ (padicValNat 2 (q + 1)) * 11 ^ (j q) * F * ∏ r ∈ C q, r at hqShape
  change t + 1 = 2 ^ (padicValNat 2 (t + 1)) * 11 ^ (j t) * J * ∏ r ∈ C t, r at htShape
  rw [hWeight hpB, pow_one, hpC, Finset.prod_singleton] at hpShape
  rw [hWeight hqB, pow_one, hqC, Finset.prod_empty, mul_one] at hqShape
  rw [htC, Finset.prod_empty, mul_one] at htShape
  have hDvdEleven {r : ℕ} (hrP : r ∈ P) : ¬ 11 ∣ r := by
    intro hDvd
    have hEq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (hP r hrP).1).mp hDvd
    exact (Finset.mem_filter.mp hrP).2 (Finset.mem_singleton.mpr hEq.symm)
  have hNoEleven {v : ℕ} (hvI : v ∈ I) : ¬ 11 ∣ ∏ d ∈ U v, d := by
    apply (by decide : Nat.Prime 11).prime.not_dvd_finsetProd
    exact fun r hr => hDvdEleven (hFreeSmall ((hEach v hvI).1 hr))
  have hPositive {v : ℕ} (hvI : v ∈ I) : 0 < ∏ d ∈ U v, d :=
    Finset.prod_pos fun r hr => (hP r (hFreeSmall ((hEach v hvI).1 hr))).1.pos
  have hpJ : padicValNat 11 (p + 1) = j p :=
    exact_eleven_weight (a := 1) (by simpa only [pow_one] using hpShape) (hNoEleven hpI)
      (hDvdEleven (hGP htG))
  have hqJ : padicValNat 11 (q + 1) = j q :=
    exact_eleven_weight (a := 1) (L := 1) (by simpa only [pow_one, mul_one] using hqShape)
      (hNoEleven hqI) (by decide)
  have htJ : padicValNat 11 (t + 1) = j t :=
    exact_eleven_weight (a := padicValNat 2 (t + 1)) (L := 1)
      (by simpa only [mul_one] using htShape) (hNoEleven htI) (by decide)
  have hpOut : p ∉ ({q, t} : Finset ℕ) := by simp [hpq, hNeT hpB]
  have hqOut : q ∉ ({t} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hNeT hqB
  have hProduct : D * F * J ≤ 10 ^ 508 := by
    simpa only [I, Finset.prod_insert hpOut, Finset.prod_insert hqOut, Finset.prod_singleton,
      D, F, Nat.mul_assoc, J] using hCap
  rw [← hpJ] at hpShape
  rw [← hqJ] at hqShape
  rw [← htJ] at htShape
  exact ⟨D, F, J, hPositive hpI, hPositive hqI, hPositive htI, hProduct, hpShape, hqShape, htShape⟩

#print axioms core45_nine_sophie_companion_cofactors

end OMA.Erdos1052Z11NineSophieCompanionCofactors
