import Erdos1052Z11SixLargeSophie486Data
import Erdos1052Z11EarlyBinaryBlockWeights
import Erdos1052Z11TwoBinaryBlockCofactor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoBinarySupplierPower486

open scoped BigOperators
open OMA.Erdos1052Z11SixLargeSophie486Data (SophieBlock486Checks)
open OMA.Erdos1052Z11TwoBinaryBlockCofactor (two_binary_block_cofactor)
open private single_factor_weight_lt from Erdos1052Z11EarlyBinaryBlockWeights

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 650

/-- The linked binary supplier and its recipient contribute at most the size
of a single normalized block. The other binary factor has eleven weight at
most 485. -/
theorem two_binary_supplier_power_le_486 {T S G : Finset ℕ} {s A D p q r : ℕ}
    (hPrime : ∀ x ∈ T, x.Prime) (hT : S ∪ G = T)
    (hSmall : (∏ x ∈ S, x) ≤ 10 ^ 503)
    (hA : SophieBlock486Checks s A) (hD : SophieBlock486Checks s D)
    (hProd : A * D ∣ ∏ x ∈ T, x) (hpq : p ≠ q)
    (hPair : G.filter (fun x => x ∣ A * D) = {p, q})
    (hr : 0 < r) (hr11 : Nat.Coprime 11 r) (hLink : r ∣ p + 1) :
    (2 : ℕ) ^ padicValNat 2 (r + 1) *
      11 ^ (padicValNat 11 (r + 1) + ∑ x ∈ G.filter (fun x => x ∣ A * D),
        padicValNat 11 (x + 1)) ≤ 11 ^ 485 * 2 ^ (s + 3) := by
  have hST : S ⊆ T := hT ▸ Finset.subset_union_left
  have hGT : G ⊆ T := hT ▸ Finset.subset_union_right
  have hLarge : (10 : ℕ) ^ 503 ≤ 10 ^ 630 := by decide +kernel
  obtain ⟨a, b, d, hOrientation, hpA, hCofactor, hdDvd⟩ := two_binary_block_cofactor
    hPrime hT (hSmall.trans_lt (hLarge.trans_lt hA.1))
    (hSmall.trans_lt (hLarge.trans_lt hD.1)) hProd hPair
  have hChecks : SophieBlock486Checks s a ∧ SophieBlock486Checks s b := by
    rcases hOrientation with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
      exact ⟨hA, hD⟩
    · rw [ha, hb]
      exact ⟨hD, hA⟩
  obtain ⟨ha, hb⟩ := hChecks
  have hdS : d ∣ ∏ x ∈ S, x := hdDvd.trans
    (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
  have hdSmall : d ≤ 10 ^ 503 :=
    (Nat.le_of_dvd (Finset.prod_pos fun x hx => (hPrime x (hST hx)).pos) hdS).trans hSmall
  have hqWeight := single_factor_weight_lt hCofactor hdSmall hb.2.2.1 hb.2.2.2
  let w := padicValNat 2 (r + 1)
  let v := padicValNat 11 (r + 1)
  let u := padicValNat 11 (p + 1)
  have hrPowers : (2 : ℕ) ^ w * 11 ^ v ∣ r + 1 :=
    ((by decide : Nat.Coprime 2 11).pow w v).mul_dvd_of_dvd_of_dvd
      pow_padicValNat_dvd pow_padicValNat_dvd
  have hpPower : (11 : ℕ) ^ u * r ∣ p + 1 :=
    (hr11.pow_left u).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hLink
  have hpPos : 0 < p := by
    have hpMem : p ∈ G.filter (fun x => x ∣ A * D) := hPair.symm ▸ Finset.mem_insert_self _ _
    exact (hPrime p (hGT (Finset.mem_filter.mp hpMem).1)).pos
  have hpSize : p ≤ a := Nat.le_of_dvd ((Nat.zero_le _).trans_lt ha.1) hpA
  have hSupplier : (2 : ℕ) ^ w * 11 ^ (v + u) ≤ 2 ^ (s + 3) := calc
    _ = (2 ^ w * 11 ^ v) * 11 ^ u := by rw [pow_add, Nat.mul_assoc]
    _ ≤ (r + 1) * 11 ^ u :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.succ_pos r) hrPowers)
    _ ≤ (2 * r) * 11 ^ u := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (11 ^ u * r) := by ac_rfl
    _ ≤ 2 * (p + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos p) hpPower)
    _ ≤ 4 * p := by omega
    _ ≤ 4 * a := Nat.mul_le_mul_left 4 hpSize
    _ ≤ 2 ^ (s + 3) := ha.2.1
  calc
    _ = ((2 : ℕ) ^ w * 11 ^ (v + u)) * 11 ^ padicValNat 11 (q + 1) := by
      rw [hPair, Finset.sum_pair hpq]
      change 2 ^ w * 11 ^ (v + (u + padicValNat 11 (q + 1))) = _
      rw [← Nat.add_assoc, pow_add, Nat.mul_assoc]
    _ ≤ 2 ^ (s + 3) * 11 ^ 485 :=
      Nat.mul_le_mul hSupplier (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := Nat.mul_comm _ _

#print axioms two_binary_supplier_power_le_486

end OMA.Erdos1052Z11TwoBinarySupplierPower486
