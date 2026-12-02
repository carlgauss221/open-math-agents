import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ElevenClusterJointWeight

open scoped BigOperators

/-- Cancel the primes in a cluster from the product of its successors and
the supplier's successor, keeping both the binary and eleven weights. -/
theorem successor_cluster_joint_weight_le {C : Finset ℕ} {z : ℕ}
    (hPrime : ∀ r ∈ C, r.Prime ∧ r ≠ 2 ∧ r ≠ 11)
    (hzFresh : z ∉ C) (hSupply : ∀ r ∈ C, ∃ q ∈ insert z C, r ∣ q + 1) :
    (2 : ℕ) ^ (∑ r ∈ C, padicValNat 2 (r + 1)) *
        11 ^ (∑ q ∈ insert z C, padicValNat 11 (q + 1)) ≤
      2 ^ C.card * (z + 1) := by
  let M := ∏ r ∈ C, r
  let K := ∑ r ∈ C, padicValNat 2 (r + 1)
  let J := ∑ q ∈ insert z C, padicValNat 11 (q + 1)
  let A := ∏ q ∈ insert z C, (q + 1)
  have hSplit : A = (z + 1) * ∏ r ∈ C, (r + 1) := Finset.prod_insert hzFresh
  have hMDvd : M ∣ A := by
    apply Finset.prod_primes_dvd A (fun r hr => (hPrime r hr).1.prime)
    intro r hr
    obtain ⟨q, hq, hDiv⟩ := hSupply r hr
    exact hDiv.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) hq)
  have hTwo : (2 : ℕ) ^ K ∣ A := by
    have hPow : (2 : ℕ) ^ K ∣ ∏ r ∈ C, (r + 1) := by
      dsimp only [K]
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
    rw [hSplit]
    exact hPow.trans (dvd_mul_left _ _)
  have hEleven : (11 : ℕ) ^ J ∣ A := by
    dsimp only [J, A]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hCoprimeTwo : Nat.Coprime 2 M := Nat.Coprime.prod_right fun r hr =>
    (Nat.coprime_primes Nat.prime_two (hPrime r hr).1).mpr (hPrime r hr).2.1.symm
  have hCoprimeEleven : Nat.Coprime 11 M := Nat.Coprime.prod_right fun r hr =>
    (Nat.coprime_primes (by decide : Nat.Prime 11) (hPrime r hr).1).mpr
      (hPrime r hr).2.2.symm
  have hWeights : (2 : ℕ) ^ K * 11 ^ J ∣ A :=
    ((by decide : Nat.Coprime 2 11).pow K J).mul_dvd_of_dvd_of_dvd hTwo hEleven
  have hProduct : (2 : ℕ) ^ K * 11 ^ J * M ∣ A :=
    ((hCoprimeTwo.pow_left K).mul_left (hCoprimeEleven.pow_left J)).mul_dvd_of_dvd_of_dvd
      hWeights hMDvd
  have hAPos : 0 < A := Finset.prod_pos fun q _ => Nat.succ_pos q
  have hMPos : 0 < M := Finset.prod_pos fun r hr => (hPrime r hr).1.pos
  have hSuccessors : (∏ r ∈ C, (r + 1)) ≤ (2 : ℕ) ^ C.card * M := calc
    _ ≤ ∏ r ∈ C, 2 * r := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun r hr => by
      have := (hPrime r hr).1.pos
      omega
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  apply Nat.le_of_mul_le_mul_right _ hMPos
  calc
    (2 : ℕ) ^ K * 11 ^ J * M ≤ A := Nat.le_of_dvd hAPos hProduct
    _ = (z + 1) * ∏ r ∈ C, (r + 1) := hSplit
    _ ≤ (z + 1) * (2 ^ C.card * M) := Nat.mul_le_mul_left _ hSuccessors
    _ = (2 ^ C.card * (z + 1)) * M := by ac_rfl

/-- When the supplier comes from the normalized eleven seed, the eleven
weights on the cluster cancel with the seed exponent. -/
theorem eleven_cluster_binary_power_le {C : Finset ℕ} {z e B : ℕ}
    (hPrime : ∀ r ∈ C, r.Prime ∧ r ≠ 2 ∧ r ≠ 11)
    (hzFresh : z ∉ C) (hSupply : ∀ r ∈ C, ∃ q ∈ insert z C, r ∣ q + 1)
    (hCard : C.card ≤ 3) (hzPos : 0 < z) (hSeed : 122 * z ∣ 1 + 11 ^ e)
    (hBudget : e ≤ B + ∑ q ∈ insert z C, padicValNat 11 (q + 1)) :
    (2 : ℕ) ^ (∑ r ∈ C, padicValNat 2 (r + 1)) ≤ 11 ^ B := by
  let J := ∑ q ∈ insert z C, padicValNat 11 (q + 1)
  have hzSeed : 122 * z ≤ 1 + 11 ^ e := Nat.le_of_dvd (Nat.add_pos_left (by decide) _) hSeed
  have hRootBound : (2 : ℕ) ^ C.card * (z + 1) ≤ 11 ^ e := calc
    _ ≤ 8 * (2 * z) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hCard) (by omega)
    _ ≤ _ := by omega
  have hJPos : 0 < (11 : ℕ) ^ J := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ hJPos
  calc
    (2 : ℕ) ^ (∑ r ∈ C, padicValNat 2 (r + 1)) * 11 ^ J ≤ 11 ^ e :=
      (successor_cluster_joint_weight_le hPrime hzFresh hSupply).trans hRootBound
    _ ≤ 11 ^ (B + J) := Nat.pow_le_pow_right (by decide) hBudget
    _ = 11 ^ B * 11 ^ J := pow_add _ _ _

#print axioms successor_cluster_joint_weight_le
#print axioms eleven_cluster_binary_power_le

end OMA.Erdos1052Z11ElevenClusterJointWeight
