import Erdos1052Z11SixLargeSophie486Data
import Erdos1052Z11ThreeLargeBinaryBlockSplitUnpacked
import Erdos1052Z11EarlyBinaryBlockWeights
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeBinarySuccessorWeights486

open scoped BigOperators
open OMA.Erdos1052Z11SixLargeSophie486Data (SophieBlock486Checks)
open OMA.Erdos1052Z11ThreeLargeBinaryBlockSplitUnpacked (three_large_binary_block_split_unpacked)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open private single_factor_weight_lt from Erdos1052Z11EarlyBinaryBlockWeights

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 600

private theorem pair_successor_eleven_power_le {b q r t : ℕ} (hb : b = q * r * t)
    (hq : 0 < q) (hr : 0 < r) (ht : 0 < t) :
    (11 : ℕ) ^ (padicValNat 11 (q + 1) + padicValNat 11 (r + 1)) ≤ 4 * b := by
  have hDvd : (11 : ℕ) ^ (padicValNat 11 (q + 1) + padicValNat 11 (r + 1)) ∣
      (q + 1) * (r + 1) := by
    rw [pow_add]
    exact mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd
  calc
    _ ≤ (q + 1) * (r + 1) := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos r)) hDvd
    _ ≤ (2 * q) * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * (q * r) := by ring
    _ ≤ 4 * b := Nat.mul_le_mul_left 4 (hb ▸ Nat.le_mul_of_pos_right (q * r) ht)

/-- A one-and-two split of the three large factors bounds the eleven power
in their successors by a constant times the size of one binary block. -/
theorem three_binary_successor_eleven_power_le_486 {T S G : Finset ℕ} {s A D : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hSG : Disjoint S G) (hT : S ∪ G = T)
    (hSmall : ∀ p ∈ S, p ≤ 10 ^ 45) (hCardS : S.card ≤ 14)
    (hSProd : (∏ p ∈ S, p) ≤ 10 ^ 503)
    (hA : SophieBlock486Checks s A) (hD : SophieBlock486Checks s D)
    (hProd : A * D ∣ ∏ p ∈ T, p)
    (hCard : (G.filter (fun p => p ∣ A * D)).card = 3) :
    (11 : ℕ) ^ (∑ p ∈ G.filter (fun p => p ∣ A * D), padicValNat 11 (p + 1)) ≤
      11 ^ 485 * 2 ^ (s + 3) := by
  obtain ⟨a, b, p, q, r, d, t, hOrient, hSet, hpq, hpr, hqr, ha, hb, _, ht⟩ :=
    three_large_binary_block_split_unpacked hPrime hSG hT hSmall hCardS hA.1 hD.1 hProd hCard
  have hAB : a * b = A * D := by
    rcases hOrient with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha', hb']
    · rw [ha', hb', mul_comm]
  have hABProd : a * b ∣ ∏ x ∈ T, x := hAB.symm ▸ hProd
  have haProd : a ∣ ∏ x ∈ T, x := (dvd_mul_right a b).trans hABProd
  have haD : d ∣ a := ha.symm ▸ dvd_mul_left d p
  have hdProd := haD.trans haProd
  have hST : S ⊆ T := hT ▸ Finset.subset_union_left
  have hGT : G ⊆ T := hT ▸ Finset.subset_union_right
  have hPD := coprime_of_mul_dvd_prime_product hPrime (ha ▸ haProd)
  have hABcoprime := coprime_of_mul_dvd_prime_product hPrime hABProd
  have hNotG {x : ℕ} (hxG : x ∈ G) (hxDvd : x ∣ d) : False := by
    have hxPrime := hPrime x (hGT hxG)
    have hxA := hxDvd.trans haD
    have hxX : x ∣ A * D := hAB ▸ hxA.trans (dvd_mul_right a b)
    have hxSet : x ∈ ({p, q, r} : Finset ℕ) := hSet ▸ Finset.mem_filter.mpr ⟨hxG, hxX⟩
    rcases Finset.mem_insert.mp hxSet with rfl | hxSet
    · have hOne := Nat.dvd_gcd (dvd_refl x) hxDvd
      rw [hPD.gcd_eq_one] at hOne
      exact hxPrime.ne_one (Nat.dvd_one.mp hOne)
    · have hxB : x ∣ b := by
        rcases Finset.mem_insert.mp hxSet with rfl | hxSet
        · rw [hb]
          exact (dvd_mul_right x r).trans (dvd_mul_right (x * r) t)
        · obtain rfl := Finset.mem_singleton.mp hxSet
          rw [hb]
          exact (dvd_mul_left x q).trans (dvd_mul_right (q * x) t)
      have hOne := Nat.dvd_gcd hxA hxB
      rw [hABcoprime.gcd_eq_one] at hOne
      exact hxPrime.ne_one (Nat.dvd_one.mp hOne)
  have hDS : T.filter (fun x => x ∣ d) ⊆ S := by
    intro x hx
    obtain ⟨hxT, hxDvd⟩ := Finset.mem_filter.mp hx
    have hxUnion : x ∈ S ∪ G := hT.symm ▸ hxT
    exact (Finset.mem_union.mp hxUnion).elim id (fun hxG => (hNotG hxG hxDvd).elim)
  have hdCap : d ≤ 10 ^ 503 := calc
    _ = ∏ x ∈ T.filter (fun x => x ∣ d), x := (prime_divisor_filter_product_eq hPrime hdProd).symm
    _ ≤ ∏ x ∈ S, x := Finset.prod_le_prod_of_subset_of_one_le' hDS
      fun x hx _ => (hPrime x (hST hx)).pos
    _ ≤ _ := hSProd
  have hChecks : SophieBlock486Checks s a ∧ SophieBlock486Checks s b := by
    rcases hOrient with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha', hb']
      exact ⟨hA, hD⟩
    · rw [ha', hb']
      exact ⟨hD, hA⟩
  have hpWeight := single_factor_weight_lt ha hdCap hChecks.1.2.2.1 hChecks.1.2.2.2
  have hPos (x : ℕ) (hx : x ∈ ({p, q, r} : Finset ℕ)) : 0 < x :=
    (hPrime x (hGT (Finset.mem_filter.mp (hSet.symm ▸ hx : x ∈ G.filter (fun x => x ∣ A * D))).1)).pos
  have hqPos : 0 < q := hPos q (by simp)
  have hrPos : 0 < r := hPos r (by simp)
  have hpOut : p ∉ ({q, r} : Finset ℕ) := by simp [hpq, hpr]
  rw [hSet, Finset.sum_insert hpOut, Finset.sum_pair hqr, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega : padicValNat 11 (p + 1) ≤ 485))
    ((pair_successor_eleven_power_le hb hqPos hrPos ht).trans hChecks.2.2.1)

#print axioms three_binary_successor_eleven_power_le_486

end OMA.Erdos1052Z11ThreeBinarySuccessorWeights486
