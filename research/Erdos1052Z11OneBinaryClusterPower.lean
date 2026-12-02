import Erdos1052Z11SixLargeSophie486Data
import Erdos1052Z11EarlyBinaryBlockWeights
import Erdos1052Z11TwoBinaryBlockCofactor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OneBinaryClusterPower

open scoped BigOperators
open OMA.Erdos1052Z11SixLargeSophie486Data (SophieBlock486Checks)
open OMA.Erdos1052Z11TwoBinaryBlockCofactor (two_binary_block_cofactor)
open private single_factor_weight_lt from Erdos1052Z11EarlyBinaryBlockWeights

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 2000

/-- A cluster with one binary supplier and at most two recipients leaves
the other binary factor with the single-block successor weight bound. -/
theorem one_binary_cluster_power_le_486 {T S G : Finset ℕ} {s A D p q W V : ℕ}
    (hPrime : ∀ r ∈ T, r.Prime) (hT : S ∪ G = T)
    (hSmall : (∏ r ∈ S, r) ≤ 10 ^ 503)
    (hA : SophieBlock486Checks s A) (hD : SophieBlock486Checks s D)
    (hProd : A * D ∣ ∏ r ∈ T, r) (hpq : p ≠ q)
    (hPair : G.filter (fun r => r ∣ A * D) = {p, q})
    (hJoint : (2 : ℕ) ^ W * 11 ^ (V + padicValNat 11 (p + 1)) ≤ 4 * (p + 1)) :
    (2 : ℕ) ^ W * 11 ^ (V + ∑ r ∈ G.filter (fun r => r ∣ A * D),
      padicValNat 11 (r + 1)) ≤ 11 ^ 485 * 2 ^ (s + 4) := by
  have hST : S ⊆ T := hT ▸ Finset.subset_union_left
  have hGT : G ⊆ T := hT ▸ Finset.subset_union_right
  have hLarge : (10 : ℕ) ^ 503 ≤ 10 ^ 630 := by decide +kernel
  obtain ⟨a, b, d, hOrientation, hpA, hb, hdDvd⟩ := two_binary_block_cofactor
    hPrime hT (hSmall.trans_lt (hLarge.trans_lt hA.1))
    (hSmall.trans_lt (hLarge.trans_lt hD.1)) hProd hPair
  have hChecks : SophieBlock486Checks s a ∧ SophieBlock486Checks s b := by
    rcases hOrientation with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
      exact ⟨hA, hD⟩
    · rw [ha, hb]
      exact ⟨hD, hA⟩
  obtain ⟨ha, hbCheck⟩ := hChecks
  have hdSmall : d ≤ 10 ^ 503 := by
    have hdProd := hdDvd.trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    exact (Nat.le_of_dvd (Finset.prod_pos fun r hr => (hPrime r (hST hr)).pos) hdProd).trans hSmall
  have hqWeight := single_factor_weight_lt hb hdSmall hbCheck.2.2.1 hbCheck.2.2.2
  have hpPos : 0 < p := by
    have hpMem : p ∈ G.filter (fun r => r ∣ A * D) := hPair.symm ▸ Finset.mem_insert_self _ _
    exact (hPrime p (hGT (Finset.mem_filter.mp hpMem).1)).pos
  have hpSize : p ≤ a := Nat.le_of_dvd ((Nat.zero_le _).trans_lt ha.1) hpA
  have hSupplier : (2 : ℕ) ^ W * 11 ^ (V + padicValNat 11 (p + 1)) ≤ 2 ^ (s + 4) := calc
    _ ≤ 4 * (p + 1) := hJoint
    _ ≤ 8 * p := by omega
    _ ≤ 8 * a := Nat.mul_le_mul_left _ hpSize
    _ = 2 * (4 * a) := by omega
    _ ≤ 2 * 2 ^ (s + 3) := Nat.mul_le_mul_left _ ha.2.1
    _ = 2 ^ (s + 4) := by rw [← pow_succ']
  rw [hPair, Finset.sum_pair hpq, ← Nat.add_assoc, pow_add, ← mul_assoc]
  have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.le_of_lt_succ hqWeight)
  exact (Nat.mul_le_mul hSupplier hPow).trans_eq (Nat.mul_comm _ _)

#print axioms one_binary_cluster_power_le_486

end OMA.Erdos1052Z11OneBinaryClusterPower
