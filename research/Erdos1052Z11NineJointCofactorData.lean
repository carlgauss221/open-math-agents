import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineSophieCompanionCofactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineJointCofactorData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private exact_eleven_weight from Erdos1052Z11NineSophieCompanionCofactors

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000

/-- The nine large exterior successors share one ordinary cofactor budget
and have the exact binary and eleven weights. -/
theorem core45_nine_joint_cofactor_data {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let C (a : ℕ) := G.filter (fun p => p ∣ a + 1)
    let w (a : ℕ) := padicValNat 2 (a + 1)
    let j (a : ℕ) := padicValNat 11 (a + 1)
    T.card ≤ 20 → G.card = 9 →
      ∃ cf : ℕ → ℕ, (∀ a ∈ G, 0 < cf a) ∧ (∏ a ∈ G, cf a) ≤ 10 ^ 508 ∧
        ∀ a ∈ G, a + 1 = 2 ^ w a * 11 ^ j a * cf a * ∏ q ∈ C a, q := by
  intro P T G C w j hCount hNine
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨hPrime, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  obtain ⟨k, U, hEach, hJoint⟩ :=
    core45_nine_joint_successor_support h hS hm4 he4 hb hCore hCount hNine (Finset.Subset.refl G)
  let cf (v : ℕ) := ∏ a ∈ U v, a
  have hOrdinary {v : ℕ} (hvG : v ∈ G) : U v ⊆ P :=
    (hEach v hvG).1.trans hFreeSmall
  have hNoElevenProd {D : Finset ℕ} (hDP : D ⊆ P) : ¬ 11 ∣ ∏ a ∈ D, a := by
    have hEleven : Nat.Prime 11 := by decide
    apply hEleven.prime.not_dvd_finsetProd
    intro a ha hDvd
    have haP := hDP ha
    have hEq := (Nat.prime_dvd_prime_iff_eq hEleven (hPrime a haP).1).mp hDvd
    exact (Finset.mem_filter.mp haP).2 (Finset.mem_singleton.mpr hEq.symm)
  have hPositive (v : ℕ) (hvG : v ∈ G) : 0 < cf v :=
    Finset.prod_pos fun a ha => (hPrime a (hOrdinary hvG ha)).1.pos
  have hShape (v : ℕ) (hvG : v ∈ G) :
      v + 1 = 2 ^ w v * 11 ^ j v * cf v * ∏ q ∈ C v, q := by
    have hOld : v + 1 = 2 ^ w v * 11 ^ k v * cf v * ∏ q ∈ C v, q :=
      (hEach v hvG).2.2
    have hCP : C v ⊆ P := (Finset.filter_subset _ _).trans hGP
    have hk : j v = k v := exact_eleven_weight hOld (hNoElevenProd (hOrdinary hvG))
      (hNoElevenProd hCP)
    rw [hk]
    exact hOld
  exact ⟨cf, hPositive, hJoint, hShape⟩

#print axioms core45_nine_joint_cofactor_data

end OMA.Erdos1052Z11NineJointCofactorData
